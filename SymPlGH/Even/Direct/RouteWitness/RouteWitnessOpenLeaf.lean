module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkHLeaf
public import SymPlGH.Even.Direct.MapAddrWords
public import SymPlGH.Even.Direct.AnchoredMapAddr
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessPartsData
public import SymPlGH.Even.Direct.Route.RouteFamData
public import SymPlGH.Even.Direct.Route.RouteOccReadIslands
public import SymPlGH.Even.Direct.Route.RouteCoresC
public import SymPlGH.Even.Direct.RouteCore.RouteCoreFactsL
public import SymPlGH.Even.Direct.Route.RouteIslandCoreWords
public import SymPlGH.Even.Direct.Route.RoutePortsIn
public import SymPlGH.Even.Direct.PortsInRoute
public import SymPlGH.Even.Direct.Route.RouteLiftedInputsAt
public import SymPlGH.Even.Direct.Route.RouteCouponFlow
public import SymPlGH.Even.Direct.Route.RouteAnchoredAt
public import SymPlGH.Even.Direct.Route.RouteTextOccs
public import SymPlGH.Even.Direct.Route.RouteTypedWordKeeps
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessSmall
public import SymPlGH.Even.Direct.Route.RouteFullRowBank
public import SymPlGH.Even.Direct.Route.RouteTableUntwisted
public import SymPlGH.Even.Direct.Route.RouteOwnerTablesL
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Even.Direct.Replay.ReplayOracle
public import SymPlGH.Even.Direct.StripPositions

/-!
# The leaves reached by the walks of the route keep the selected parts and read lines

See Theorem 14.1 and Lemmas 13.27, 14.24, 14.34, 14.36 and 14.37, read at the lifts of the
letters (Lemmas 13.25 and 13.27).

Moving the ports of an expression to ports carrying the same words keeps the conditions of the island cores and the
island-aware condition on the occurrences (`CExpr.OccReadS.mapAddr`, `CExpr.OccReadOI.mapAddr`), the boundary words
of its nodes and of its nodes outside the island cores (`CExpr.BoundaryIn.mapAddr`, `CExpr.PortsInC.mapAddr`) and its
occurrence nodes (`CExpr.OccsAll.mapAddr`).

A leaf of the evaluator keeps the selected parts at the lifts on an output word off the summed letters where the
occurrences of coupons carrying positions keep them off the summed letters (`routeLeaf_keepsSelL_S`), and so does every
leaf reached by the walk, with port words of line letters (`routeWalk_hleafS`).

At the route the expression of an entry is the compiled expression of the decorated replay with its ports moved
(`routeFamCf_eq`). The compiled expression has the island-aware condition on the occurrences (`routeDecoExpr_occReadOI`:
its owners translate their islands to island cores and their coupons outside the islands are no decoders), its
boundary words outside the island cores in old letters, lines off the summed letters (`routeDecoExpr_portsInC`), and
its island cores with summed decoder legs (`routeMoved_coresC`); its occurrences carry positions at the coupons of
the route exactly when the typed coupons do (`routeCompressReplayC_occsAll_carries`). The coupons carrying positions
of the typed datum keep the selected parts off the summed letters (`routeTD_typedCouponSelS`), so the coupons pulled
back from them do at the lifts (`couponSelSL_of_typed`); the typed entries and read cups keep them off the summed
letters and every coupon carries the positions off the summed letters. So every leaf reached by the walk of an entry
keeps the selected parts at the lifts and reads lines (`routeWitnessOpen_hleaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)


/-! ## The conditions on the occurrences and the boundary words with the ports moved -/

section MapAddr

variable {L : ExactFieldPresentation} {R : RecordDatum L} {carries : Fin R.signature.coupons → Bool}
  {f : ℕ × Bool → ℕ × Bool}

/-- **Moving the ports keeps the condition of the island cores on the occurrences.** -/
theorem CExpr.OccReadS.mapAddr : ∀ {c : CExpr R.signature}, CExpr.OccReadS carries c →
    CExpr.OccReadS carries (c.mapAddr f)
  | .occ _, h => h
  | .comp g h, hc => by
      show (occReadNode carries (g.mapAddr f) (h.mapAddr f) || occReadLeg carries (g.mapAddr f) (h.mapAddr f)) =
          true ∨ (CExpr.OccReadS carries (g.mapAddr f) ∧ CExpr.OccReadS carries (h.mapAddr f))
      rw [occReadNode_mapAddr carries f g h, occReadLeg_mapAddr carries f g h]
      exact hc.imp id fun h' => ⟨CExpr.OccReadS.mapAddr h'.1, CExpr.OccReadS.mapAddr h'.2⟩
  | .tensor _ _, hc => ⟨CExpr.OccReadS.mapAddr hc.1, CExpr.OccReadS.mapAddr hc.2⟩
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

variable {island : CExpr R.signature → Bool}
  (hisl : ∀ J : CExpr R.signature, island (J.mapAddr f) = island J)

include hisl in
/-- **Moving the ports keeps the island-aware condition of the occurrences**, at an island test kept by the moves. -/
theorem CExpr.OccReadOI.mapAddr : ∀ {c : CExpr R.signature}, CExpr.OccReadOI carries island c →
    CExpr.OccReadOI carries island (c.mapAddr f)
  | .occ _, h => h
  | .comp g h, hc => by
      have he : island (.comp (g.mapAddr f) (h.mapAddr f)) = island (.comp g h) := hisl (.comp g h)
      show (island (.comp (g.mapAddr f) (h.mapAddr f)) = true ∧
          CExpr.OccReadS carries (.comp (g.mapAddr f) (h.mapAddr f))) ∨
        occReadNode carries (g.mapAddr f) (h.mapAddr f) = true ∨
          (CExpr.OccReadOI carries island (g.mapAddr f) ∧ CExpr.OccReadOI carries island (h.mapAddr f))
      rw [he, occReadNode_mapAddr carries f g h]
      rcases hc with ⟨hi, hs⟩ | hr | ⟨hg, hh⟩
      · exact Or.inl ⟨hi, CExpr.OccReadS.mapAddr (c := .comp g h) hs⟩
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr ⟨CExpr.OccReadOI.mapAddr hg, CExpr.OccReadOI.mapAddr hh⟩)
  | .tensor _ _, hc => ⟨CExpr.OccReadOI.mapAddr hc.1, CExpr.OccReadOI.mapAddr hc.2⟩
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

variable {X : CompressedExpansion R.signature} {ws ws' : WordProgram} {good₀ : Fin R.letters → Prop}

omit hisl in
/-- **Moving the ports to ports carrying the same words keeps the boundary words of a node.** -/
theorem CExpr.BoundaryIn.mapAddr {c : CExpr R.signature} (h : CExpr.BoundaryIn X ws good₀ c)
    (hm : c.PortsMoved ws ws' f) :
    CExpr.BoundaryIn X ws' good₀ (c.mapAddr f) := fun E ps hE =>
  h E ps (by rwa [expandVars_mapAddr X c hm] at hE)

include hisl in
/-- **Moving the ports to ports carrying the same words keeps the boundary words outside the island cores**, at an
island test kept by the moves. -/
theorem CExpr.PortsInC.mapAddr : ∀ {c : CExpr R.signature}, CExpr.PortsInC island X ws good₀ c → c.PortsMoved ws ws' f →
    CExpr.PortsInC island X ws' good₀ (c.mapAddr f)
  | .comp g h, hc, hm => by
      have he : island (.comp (g.mapAddr f) (h.mapAddr f)) = island (.comp g h) := hisl (.comp g h)
      show CExpr.PortsInC island X ws' good₀ (.comp (g.mapAddr f) (h.mapAddr f))
      unfold CExpr.PortsInC at hc ⊢
      by_cases hi : island (.comp g h) = true
      · rw [ite_eq_left (he.trans hi)]
        rw [ite_eq_left hi] at hc
        exact CExpr.BoundaryIn.mapAddr (c := .comp g h) hc hm
      · rw [ite_eq_right (by rw [he]; exact hi)]
        rw [ite_eq_right hi] at hc
        exact ⟨CExpr.PortsInC.mapAddr hc.1 hm.1, CExpr.PortsInC.mapAddr hc.2 hm.2⟩
  | .tensor _ _, hc, hm => ⟨CExpr.PortsInC.mapAddr hc.1 hm.1, CExpr.PortsInC.mapAddr hc.2 hm.2⟩
  | .occ _, hc, hm => CExpr.BoundaryIn.mapAddr hc hm
  | .read _, hc, hm => CExpr.BoundaryIn.mapAddr hc hm
  | .table _ _ _, hc, hm => CExpr.BoundaryIn.mapAddr hc hm
  | .identity _, hc, hm => CExpr.BoundaryIn.mapAddr hc hm
  | .cup _, hc, hm => CExpr.BoundaryIn.mapAddr hc hm
  | .cap _, hc, hm => CExpr.BoundaryIn.mapAddr hc hm
  | .select _, hc, hm => CExpr.BoundaryIn.mapAddr hc hm

end MapAddr

/-! ## The leaves at coupons carrying positions off the summed letters -/

section HLeafS

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool) (smT : Fin RT.letters → Bool)
  (hsm : ∀ l a, smT (T.lo l a) = sm a)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (M : MoritaLines RT laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (A : H → Matrix RT.Reg RT.Reg L.K) (act : H → RT.Perms → RT.Perms)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  {lo : Letter → Fin R₀.letters} {hdual : ∀ a, lo (dualLetter a) = R₀.dual (lo a)} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo) (v.map lo))} {ws : WordProgram}
  {carries : Fin R₀.signature.coupons → Bool} (closeL localL stripL leafL : ℕ → Bool)

include hsm in
/-- **Every leaf of the evaluator keeps the selected parts at the lifts on an output word off the summed letters,
the coupons carrying positions keeping them off the summed letters** (Lemmas 13.27, 14.24, 14.34, 14.36 and 14.37): an
occurrence of a coupon carrying positions keeps them off the summed letters, so on its output word off the summed
letters (`keepsSelL_of_keepsSelSL`); an island core and a table entry as in `routeLeaf_keepsSelL`; every other leaf
directly (`routeLeaf_keepsSelL_easy`, which reads no coupon carrying positions there). The occurrences of coupons
carrying positions are read at a second test `carriesS` of the coupons carrying positions off the summed letters. -/
theorem routeLeaf_keepsSelL_S (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
      couponOutT (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
        T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
      TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
    {carriesS : Fin R₀.signature.coupons → Bool}
    (couponSelS : T.CouponSelSL laws sm hreaders couponOutL mat A act carriesS)
    (hXU : ∀ l us vs e, (datumExpansionAt lo hdual rail table).table l us vs = some e → Expr.Untwisted T.σ e)
    (hXK : ∀ l us vs e, (datumExpansionAt lo hdual rail table).table l us vs = some e → ∀ ρ h,
      KeepsSelS laws smT couponOutT (LiftedLetters.typedImage I ρ e h))
    (hcupK : ∀ W e, (datumExpansionAt lo hdual rail table).cup W = some e → ∃ h : Expr.Untwisted T.σ e, ∀ ρ,
      KeepsSelS laws smT couponOutT (LiftedLetters.typedImage I ρ e h))
    (hk : LiftedLetters.CouponFlowSL sm couponOutL) :
    ∀ g : CExpr R₀.signature, IsEvalLeaf carries (isIslandC closeL) g →
      CExpr.OccReadOI carries (isIslandC closeL) g → (∀ k, g = .occ k → carries k = true → carriesS k = true) →
      (isIslandC closeL g = true → IslandCoreCK closeL localL stripL leafL g ∧ EnlargedLegsC sm lo ws g) →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {qs : List ℕ},
      CExpr.expandVars (datumExpansionAt lo hdual rail table) ws g = some (E, qs) → (∀ a ∈ E.2.1, sm a = false) →
        T.KeepsSelL R₀.readerCount hreaders couponOutL laws mat A act E.2.2 := by
  intro g hg ho hS hcore E qs hE hout
  cases hi : isIslandC closeL g with
  | true =>
      obtain ⟨hc, hlg⟩ := hcore hi
      exact keepsSelL_islandCore T sm smT hsm I hreaders A hA1 act hact couponOutT couponOutL hco couponLettersL hA hT
        hR hXU hXK hcupK hk closeL localL stripL leafL hc hlg hE hout
  | false =>
      by_cases ht : ∃ l a b, g = .table l a b
      · obtain ⟨l, a, b, rfl⟩ := ht
        obtain ⟨e', he', rfl, -⟩ := LiftedLetters.expandVars_table_inv hE
        exact keepsSelL_of_keepsSelSL T sm smT hsm hout
          (T.keepsSelSL_of_typed sm smT hsm I laws hreaders A hA1 act hact couponOutT couponOutL hco couponLettersL e'
            (hXU l _ _ e' he') fun ρ => hXK l _ _ e' he' ρ _)
      · cases g with
        | occ k =>
            simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
            obtain ⟨rfl, -⟩ := hE
            exact keepsSelL_of_keepsSelSL T sm smT hsm hout fun ρ ℓ tu htu hc =>
              couponSelS k (hS k rfl ho) ρ ℓ tu htu hc
        | comp g₁ g₂ =>
            have hor : occReadNode carries g₁ g₂ = true := by
              have h' : (isIslandC closeL (.comp g₁ g₂) || occReadNode carries g₁ g₂) = true := hg
              rw [hi, Bool.false_or] at h'
              exact h'
            obtain ⟨k, ls, rfl, rfl, hk0⟩ := eq_of_occReadNode hor
            have hor' : occReadNode (fun _ => false) (.occ k : CExpr R₀.signature) (.select ls) = true := rfl
            have hev : IsEvalLeaf (fun _ => false) (isIslandC closeL)
                (.comp (.occ k) (.select ls) : CExpr R₀.signature) := by
              show (isIslandC closeL (.comp (.occ k) (.select ls)) || occReadNode (fun _ => false) (.occ k)
                (.select ls)) = true
              rw [hor', Bool.or_true]
            exact routeLeaf_keepsSelL_easy T R₀.readerCount hreaders couponOutL couponLettersL hA hT hR
              (carries := fun _ => false) (fun _ h => absurd h Bool.false_ne_true) _ hev hi
              (fun l a b h => ht ⟨l, a, b, h⟩) (Or.inr (Or.inl hor')) hE
        | tensor _ _ => exact hg.elim
        | read a₀ =>
            exact routeLeaf_keepsSelL_easy T R₀.readerCount hreaders couponOutL couponLettersL hA hT hR
              (carries := fun _ => false) (fun _ h => absurd h Bool.false_ne_true) (.read a₀) trivial hi
              (fun l a b h => ht ⟨l, a, b, h⟩) trivial hE
        | select a₀ =>
            exact routeLeaf_keepsSelL_easy T R₀.readerCount hreaders couponOutL couponLettersL hA hT hR
              (carries := fun _ => false) (fun _ h => absurd h Bool.false_ne_true) (.select a₀) trivial hi
              (fun l a b h => ht ⟨l, a, b, h⟩) trivial hE
        | identity a₀ =>
            exact routeLeaf_keepsSelL_easy T R₀.readerCount hreaders couponOutL couponLettersL hA hT hR
              (carries := fun _ => false) (fun _ h => absurd h Bool.false_ne_true) (.identity a₀) trivial hi
              (fun l a b h => ht ⟨l, a, b, h⟩) trivial hE
        | cup a₀ =>
            exact routeLeaf_keepsSelL_easy T R₀.readerCount hreaders couponOutL couponLettersL hA hT hR
              (carries := fun _ => false) (fun _ h => absurd h Bool.false_ne_true) (.cup a₀) trivial hi
              (fun l a b h => ht ⟨l, a, b, h⟩) trivial hE
        | cap a₀ =>
            exact routeLeaf_keepsSelL_easy T R₀.readerCount hreaders couponOutL couponLettersL hA hT hR
              (carries := fun _ => false) (fun _ h => absurd h Bool.false_ne_true) (.cap a₀) trivial hi
              (fun l a b h => ht ⟨l, a, b, h⟩) trivial hE
        | table l a b => exact absurd ⟨l, a, b, rfl⟩ ht

include hsm in
/-- **Every leaf of the evaluator reached by the walk keeps the selected parts at the lifts and has port words of line
letters, the coupons carrying positions keeping them off the summed letters** (Theorem 14.1 and
Lemmas 14.34, 14.36 and 14.37; the field `hleaf` of the walk of a text of the route): as
`routeWalk_hleaf`, the leaves kept by
`routeLeaf_keepsSelL_S`. -/
theorem routeWalk_hleafS (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g) (hA : TwistLaws RT A act)
    (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
      couponOutT (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
        T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
      TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
    {carriesS : Fin R₀.signature.coupons → Bool}
    (couponSelS : T.CouponSelSL laws sm hreaders couponOutL mat A act carriesS)
    (hXU : ∀ l us vs e, (datumExpansionAt lo hdual rail table).table l us vs = some e → Expr.Untwisted T.σ e)
    (hXK : ∀ l us vs e, (datumExpansionAt lo hdual rail table).table l us vs = some e → ∀ ρ h,
      KeepsSelS laws smT couponOutT (LiftedLetters.typedImage I ρ e h))
    (hcupK : ∀ W e, (datumExpansionAt lo hdual rail table).cup W = some e → ∃ h : Expr.Untwisted T.σ e, ∀ ρ,
      KeepsSelS laws smT couponOutT (LiftedLetters.typedImage I ρ e h))
    (hk : LiftedLetters.CouponFlowSL sm couponOutL) {c : CExpr R₀.signature}
    (hOI : CExpr.OccReadOI carries (isIslandC closeL) c)
    (hS : ∀ k, RouteWalkNode carries (isIslandC closeL) c (.occ k) → carries k = true → carriesS k = true)
    (hcores : CExpr.CoresC closeL localL stripL leafL sm lo ws c)
    (hports : CExpr.PortsInC (isIslandC closeL) (datumExpansionAt lo hdual rail table) ws
      (fun a => (∀ l, M.isLine (T.lo l a)) ∧ sm a = false) c) :
    ∀ g : CExpr R₀.signature, RouteWalkNode carries (isIslandC closeL) c g →
      IsEvalLeaf carries (isIslandC closeL) g → ∀ {E : Σ u v, OExpr R₀.signature u v} {qs : List ℕ},
        CExpr.expandVars (datumExpansionAt lo hdual rail table) ws g = some (E, qs) →
          T.KeepsSelL R₀.readerCount hreaders couponOutL laws mat A act E.2.2 ∧
            (∀ a ∈ E.1, ∀ l, M.isLine (T.lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, M.isLine (T.lo l a) := by
  intro g hg hev E qs hE
  have key := RouteWalkNode.prop_of (P := fun g => CExpr.OccReadOI carries (isIslandC closeL) g ∧
      CExpr.CoresC closeL localL stripL leafL sm lo ws g ∧ CExpr.PortsInC (isIslandC closeL)
        (datumExpansionAt lo hdual rail table) ws (fun a => (∀ l, M.isLine (T.lo l a)) ∧ sm a = false) g)
    (fun f g hl h => by
      have hi : isIslandC closeL (.comp f g) = false := (Bool.or_eq_false_iff.mp hl).1
      have ho := CExpr.occReadOI_comp carries (isIslandC closeL) f g h.1 hl
      have hcs := h.2.1.comp hi
      exact ⟨⟨ho.1, hcs.1, h.2.2.comp_left hi⟩, ⟨ho.2, hcs.2, h.2.2.comp_right hi⟩⟩)
    (fun f g h => by
      have ho := CExpr.occReadOI_tensor carries (isIslandC closeL) f g h.1
      exact ⟨⟨ho.1, h.2.1.1, h.2.2.tensor_left⟩, ⟨ho.2, h.2.1.2, h.2.2.tensor_right⟩⟩) hg ⟨hOI, hcores, hports⟩
  have hb := key.2.2.boundary_in E qs hE
  exact ⟨routeLeaf_keepsSelL_S T sm smT hsm I hreaders A act couponOutT couponOutL closeL localL stripL leafL hA1 hact
      hA hT hR hco couponLettersL couponSelS hXU hXK hcupK hk g hev key.1 (fun k hk' => hS k (hk' ▸ hg))
      key.2.1.core hE fun a ha => (hb.2 a ha).2,
    fun a ha => (hb.1 a ha).1, fun a ha => (hb.2 a ha).1⟩

end HLeafS

/-! ## The occurrence nodes with the ports moved -/

section Occs

variable {n : ℕ} {S : CouponSignature n} {P : Fin S.coupons → Prop} {f : ℕ × Bool → ℕ × Bool}

/-- **Moving the ports keeps the occurrence nodes.** -/
theorem CExpr.OccsAll.mapAddr : ∀ {c : CExpr S}, c.OccsAll P → (c.mapAddr f).OccsAll P
  | .occ _, h => h
  | .comp _ _, h => ⟨CExpr.OccsAll.mapAddr h.1, CExpr.OccsAll.mapAddr h.2⟩
  | .tensor _ _, h => ⟨CExpr.OccsAll.mapAddr h.1, CExpr.OccsAll.mapAddr h.2⟩
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

end Occs

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => routeTD X (routeTyping X)
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "ISL" => isIslandC (coreCloseL (routeIslandKinds X))
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "𝐏𝐟" => routeFamPf X p hpos TP ss rd S
local notation "𝐜𝐟" => routeFamCf X p hpos S
local notation "XE" => datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X)
  (routeTableSide X).table
local notation "TT" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
local notation "𝐡𝐮𝐧" => fun b => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜 b).symm
local notation "𝐡𝐫₀" => routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)
local notation "𝐡𝐩" => routeTD_readerCount_pos X (routeML X)
local notation "𝐈" => routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
  X.finite) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _)
  (fun _ => rfl)
local notation "𝐎𝐓" => kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X))
local notation "𝐎𝐋" => couponOutLOf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 𝐡𝐮𝐧 𝐈 𝐎𝐓
local notation "𝐬𝐦" => RouteCoupons.routeSm (routeKeyData X (routeTyping X))
local notation "𝐬𝐦𝐓" => typedSm (routeKeyData X (routeTyping X)) (ClassVariant D DL DR C)
local notation "𝐩𝐜" => pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X))
local notation "𝐆" => fun a => (∀ l, (routeML X).isLine ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l a)) ∧
  RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = false

/-! ## The compiled expression of the decorated replay -/

/-- **The compiled expression of the decorated replay of the route has the island-aware condition on the
occurrences** (Lemmas 14.34 and 14.37): at the respelled terminal state of a typed state with the shapes of the
route, the nodes of list `1` are identities, and every owner recipe is `RecipeOI` (`recipeOI_of_islandsAt`): its
islands translate to island cores with independent leg addresses (`routeDeco_islandsAt`, `routeDeco_islandCores`), its
cap words inside the islands carry no cut and compile to plain caps (`routeDeco_capsUncut`, `routeDeco_capPlain`), its
compiled caps hold no occurrence (`occReadOI_cutCap`) and its coupons outside the islands are no decoders
(`routeDeco_decOutR`). -/
theorem routeDecoExpr_occReadOI {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p) :
    CExpr.OccReadOI (routeCarry X) ISL (routeDecoExpr X p) :=
  occReadOI_compressReplayC (routeCarry X) ISL (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
    (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p) fun v hv =>
      occReadOI_nodeExprC (routeCarry X) ISL (routeTableSide X).NT (routeTable X (routeTyping X))
        (respellState p).1.1 (routeDecoWords X p) ((routeDeco X p).addrOf (respellState p))
        ((routeDeco X p).raOf (respellState p)) (decoCapOf (routeTableSide X).NT (routeDeco X p) (respellState p)) v
        (fun l _ _ => by rw [routeTableSide_listOneNode X]; trivial)
        (fun r hr => recipeOI_of_islandsAt (routeCarry X) (coreCloseL (routeIslandKinds X))
          (coreLocalL (routeIslandKinds X)) (coreStripL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X))
          (routeTableSide X).NT (routeDecoWords X p) ((routeDeco X p).raOf (respellState p))
          (decoCapOf (routeTableSide X).NT (routeDeco X p) (respellState p))
          (fun e he _ => (routeDeco_islandCores p e he).1) (routeDeco_capPlain X p)
          (fun _ => occReadOI_cutCap _ _ _ _ _) r (routeDeco_islandsAt hT typed hs v hv r hr)
          (routeDeco_capsUncut hT hs v hv r hr) (routeDeco_decOutR hT hs v hv r hr))

/-- **The boundary words of the compiled expression of the decorated replay of the route outside its island cores
are lines at every lift off the summed letters** (Theorem 14.1 and Lemma 14.37): they are old
(`routeCompress_portsInC`, the owners reading old letters at their ports and the ends of their cores by
`routePortsIn_terminal`), and the old letters are lines off the summed letters (`routeGood_old`). -/
theorem routeDecoExpr_portsInC {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p) :
    CExpr.PortsInC ISL (routeEx X) (routeDecoWords X p) 𝐆 (routeDecoExpr X p) :=
  routeCompress_portsInC X hT hprobes hs (coreCloseL (routeIslandKinds X))
    (fun l h => by
      rwa [(routeTable X (routeTyping X)).coreClose_eq_coreCloseL (routeCoreNodup X (routeTyping X))] at h)
    𝐆 (fun x hx => routeGood_old X (routeTyping X) (routeML X) (routeML_isLine X) (routePerm X) x hx)
    (fun v hv r hr => (routePortsIn_terminal X hT typed.2.2.1 hs v hv r hr).1)
    (fun v hv r hr => (routePortsIn_terminal X hT typed.2.2.1 hs v hv r hr).2)

/-! ## Over the family of walks at the inputs -/

variable (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
  (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
  (S : Input D → KeySLP)

/-- **The expression of the walk at an input is the compiled expression of the decorated replay with its ports moved
through the address map of the compressed program** (`finalW_fst`). -/
theorem routeFamCf_eq (ξ : Input D) :
    𝐜𝐟 ξ = (routeDecoExpr X (p ξ)).mapAddr fun q => (phiOf PHI[p ξ, S ξ] q.1, q.2) := by
  have h : (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X (p ξ)) hpos
      TLab CO (routeRail X) (respellState (p ξ))).1 = routeDecoExpr X (p ξ) :=
    finalW_fst _ _ _ _ _ _ _ _ _ _ _ _ _
  unfold routeFamCf routeExpr
  rw [h]

/-- **Every leaf reached by the walk of an entry of the route keeps the selected parts at the lifts and has port words
of line letters** (Theorem 14.1 and Lemmas 13.27, 14.24, 14.34, 14.36 and 14.37; the condition `hleaf` of the
data of the support witness): at the facts of the final state of every walk, with the ports of the compiled
expression moved to the compressed program carrying their words (`hc`), the expression of the walk has the
island-aware condition on the occurrences, its island cores with summed decoder legs and its boundary words outside
the island cores lines off the summed letters, each moved from the compiled expression (`routeFamCf_eq`); its
occurrences carrying positions carry them at the typed datum; and the coupons carrying positions, the typed entries,
the read cups and the coupons of the route keep the selected parts and carry the positions off the summed letters at
the lifts. So `routeWalk_hleafS` applies. -/
theorem routeWitnessOpen_hleaf (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (hc : ∀ ξ, (routeDecoExpr X (p ξ)).PortsMoved (routeDecoWords X (p ξ)) (eraseDecorated (𝐏𝐟 ξ)) fun q =>
      (phiOf PHI[p ξ, S ξ] q.1, q.2)) :
    ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, RouteWalkNode (routeCarry X) ISL (𝐜𝐟 ξ) g →
      IsEvalLeaf (routeCarry X) ISL g → ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ},
      CExpr.expandVars XE (eraseDecorated (𝐏𝐟 ξ)) g = some (E, qs) →
        (TT).KeepsSelL (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐎𝐋
          (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 E.2.2 ∧
          (∀ a ∈ E.1, ∀ l, (routeML X).isLine ((TT).lo l a)) ∧ ∀ a ∈ E.2.1, ∀ l, (routeML X).isLine ((TT).lo l a) := by
  intro ξ g hg hev E qs hE
  have hcf := routeFamCf_eq X p hpos S ξ
  have hOI : CExpr.OccReadOI (routeCarry X) ISL (𝐜𝐟 ξ) := by
    rw [hcf]
    exact CExpr.OccReadOI.mapAddr (isIslandC_mapAddr _)
      (routeDecoExpr_occReadOI X (hst ξ).hT (hst ξ).typed (hst ξ).hshp)
  have hports : CExpr.PortsInC ISL XE (eraseDecorated (𝐏𝐟 ξ)) 𝐆 (𝐜𝐟 ξ) := by
    rw [hcf]
    exact CExpr.PortsInC.mapAddr (isIslandC_mapAddr _)
      (routeDecoExpr_portsInC X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hshp) (hc ξ)
  have hcores : CExpr.CoresC (coreCloseL (routeIslandKinds X)) (coreLocalL (routeIslandKinds X))
      (coreStripL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X)) 𝐬𝐦 𝐂₀.lo (eraseDecorated (𝐏𝐟 ξ))
      (𝐜𝐟 ξ) := by
    rw [hcf]
    exact routeMoved_coresC (hst ξ).hT (hst ξ).typed (hst ξ).hshp (fun _ => rfl) (hc ξ)
  have hocc : (𝐜𝐟 ξ).OccsAll fun k => 𝐩𝐜 k = routeCarry X k := by
    rw [hcf]
    exact CExpr.OccsAll.mapAddr
      (routeCompressReplayC_occsAll_carries X (routeDeco X (p ξ)) (respellState (p ξ)))
  have hS : ∀ k, RouteWalkNode (routeCarry X) ISL (𝐜𝐟 ξ) (.occ k) → routeCarry X k = true → 𝐩𝐜 k = true :=
    fun k hk hk' => Eq.trans (show 𝐩𝐜 k = routeCarry X k from
      RouteWalkNode.prop_of (P := fun g => g.OccsAll fun k => 𝐩𝐜 k = routeCarry X k)
        (fun _ _ _ h => h) (fun _ _ h => h) hk hocc) hk'
  have hmate := tablePerm_dual D DL DR C X.fixed X.finite
  have hco := couponOutLOf_spec TT (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
    𝐮𝐧 𝐡𝐮𝐧 𝐈 𝐎𝐓 (routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X))
    (kindCouponOut_letters (routeTDatum X) 𝐡𝐩)
  have hcoL := routeCouponLetters X 𝐡𝐩
  have hsm : ∀ l a, 𝐬𝐦𝐓 ((TT).lo l a) = 𝐬𝐦 a := fun l a => typedSm_routeLifted 𝐂 𝐟 𝐜 a l
  have hk := LiftedLetters.couponFlowSL_of_typed (T := TT) (sm := 𝐬𝐦) (smT := 𝐬𝐦𝐓) (hsm := hsm) (I := 𝐈)
    (hreaders := 𝐡𝐫₀) (couponOutT := 𝐎𝐓) (couponOutL := 𝐎𝐋) (hco := hco) (routeTD_couponFlowS X 𝐡𝐩)
  have hsel := LiftedLetters.couponSelSL_of_typed (T := TT) (sm := 𝐬𝐦) (smT := 𝐬𝐦𝐓) (hsm := hsm) (I := 𝐈)
    (laws := routeTD_laws X (routeTyping X)) (hreaders := 𝐡𝐫₀) (B := routeTwist X (routeTyping X))
    (hB1 := (routeTwist_laws X (routeTyping X)).one) (act := 𝔞) (hact := fun g => copySlotConj_one _ _ g)
    (couponOutT := 𝐎𝐓) (couponOutL := 𝐎𝐋) (hco := hco) (couponLettersL := hcoL) 𝐩𝐜
    (fun ρ k => typedCarries_coupon (I := 𝐈) 𝐂 𝐟 𝐜 (routeCouponsAt X (routeTyping X))
      (routeTypedCouponsOf X (routeTyping X)) rfl ρ k)
    (routePullCarries_untwisted X)
    (routeTD_typedCouponSelS X (routeTyping X) 𝐡𝐩 (routeTD_laws X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) (routeLetters X).conj_emb)
  have hcupU := untwisted_readCup (R := 𝐂₀.datum 𝐟 𝐜) (TT).σ 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))
    (routeLifted_σ_lo_dual 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ hmate)
  exact routeWalk_hleafS (T := TT) (sm := 𝐬𝐦) (smT := 𝐬𝐦𝐓) (hsm := hsm) (I := 𝐈) (M := routeML X)
    (hreaders := 𝐡𝐫₀) (A := routeTwist X (routeTyping X)) (act := 𝔞) (couponOutT := 𝐎𝐓) (couponOutL := 𝐎𝐋)
    (closeL := coreCloseL (routeIslandKinds X)) (localL := coreLocalL (routeIslandKinds X))
    (stripL := coreStripL (routeIslandKinds X)) (leafL := coreLeafL (routeIslandKinds X))
    (hA1 := (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _ g)
    (hA := routeTwist_laws X (routeTyping X))
    (hT := routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) hmate (routeTD_laws X (routeTyping X)))
    (hR := routeTD_twistsReaders X (routeTyping X) (routePerm X) _ 𝐡𝐫₀) (hco := hco) (couponLettersL := hcoL)
    (couponSelS := hsel) (hXU := routeTableSide_untwisted X)
    (hXK := fun l us vs e₀ he ρ h => routeTD_keepsSelS_typedImage_routeCoreTable X (routeTyping X)
      (routeTD_rangeSection X (routeTyping X)) (routeLetters X).conj_emb (routeTD_laws X (routeTyping X)) (I := 𝐈)
      rfl 𝐡𝐩 (routeTD_couponFlowS X 𝐡𝐩) (routeLine X (routeTyping X))
      ((routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false))
      (routeTable X (routeTyping X)).islandLabel (exists_routeBankLetter X).choose_spec
      (routeChartAt X (routeTyping X) 𝐟 𝐜) (fun _ _ _ => rfl) (routeStripAt X (routeTyping X) 𝐟 𝐜)
      (fun _ _ _ => rfl) (routeRail X) TLab CO (routeTable_transport_bank X) l us vs e₀ he ρ h)
    (hcupK := fun W e he => by
      simp only [datumExpansionAt] at he
      obtain rfl := Option.some.inj he
      exact ⟨hcupU W, fun ρ => LiftedLetters.keepsSelS_typedReadCup (R₀ := 𝐂₀.datum 𝐟 𝐜) 𝐈
        (routeTD_laws X (routeTyping X)) (routeWord_hlo X) (routeWord_hmate X) (routeWord_hdual X)
        (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (𝐂.lo_dual_datum (f := 𝐟) (conj := 𝐜))
        (fun ρ a => routeTypedCoupon_cup_lo (routeTypedCouponsOf X (routeTyping X)) hmate ρ a) 𝐬𝐦𝐓
        (kindCouponOut_letters (routeTDatum X) 𝐡𝐩) W ρ (hcupU W)⟩)
    (hk := hk) (hOI := hOI) (hS := hS) (hcores := hcores) (hports := hports) g hg hev hE

end Route

end SymPlGH.Record.Direct
