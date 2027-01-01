module

public import SymPlGH.Even.Direct.Route.RouteIslandForced
public import SymPlGH.Even.Direct.Route.RouteTableSide
public import SymPlGH.Even.Direct.Route.RouteTypedClosure
public import SymPlGH.Even.Direct.Route.RouteTDReaders
public import SymPlGH.Evaluation.Odd.Record.DatumMirrorExpr

/-!
# The data of the island cores of the route at the lifts

Lemmas 14.13 and 14.37, with Lemma 14.24.

The table of the route with the island cores gives the data `RouteIslandC` of the island evaluation
(`routeIslandCOf`):

* the label tests of the closure, local, strip and leaf coupons by the kinds of the island core labels;
* the gate family of the enlarged strips (`stripGate`) at the leg ports of the two shores, the good letters the letters
  of the old names: its gates keep the leg ports, a good letter is its own far letter, the leg ports and the good
  letters with their duals obey the permutations of the lifts by the mate law and the rails of permutation one, the
  typed good letters are line letters and a typed letter determines its letter and its lift (`routeGateLaws`);
* the gates and every entry forced at the typed datum, from the naturality at every lift of the rail coupons, the COPY
  coupons of the rail letters, the genuine cups and caps, the closures onto the rails and the letter transports through
  the old letters;
* the strip entries the read gates of their far words, words of old letters (Lemma 14.37: intervals of old ribbons);
* the entries determined by their datum words, the closed entry the identity, the finitely many closure, local and
  leaf entries and the bound of the ports, by the kinds of the labels.

At the route (`routeIslandC`) the letter transport through an old letter of a name that is no bank current is zero
(Lemma 14.24: the transport keys whose current is no current carry the zero tensor; Lemma 14.13 transports currents
only, `routeTransIdx_zero`), so natural at every lift (`routeLiftNatural_of_zero`), and the transports of the bank
currents are natural by their gate data (`routeTD_transport_liftNatural`): every letter transport through an old
letter is natural (`routeTD_tp_liftNatural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The gate family at the lifts -/

section Generic

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V}
  {laws : (TD.datum f conj).Laws} {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}

omit [StarRing L.K] in
/-- **A coupon of the table with zero entries is natural at the typed datum at every lift**: the zero map is twisted
by every twist. -/
theorem routeLiftNatural_of_zero (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (k : Fin C.coupons)
    (h0 : ∀ o i, C.couponTable k o i = 0) : RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj k) := by
  have hc : ∀ o i, (C.datum f conj).coupon k o i = 0 := fun o i =>
    (EvenDatumCore.coupon_entry C hf (RingHom.id L.K) (fun _ => rfl) k o i).trans (by rw [h0]; rfl)
  have hm : routeMat C f conj (C.tableCoupon f conj k) = 0 := by
    ext y x
    rw [routeMat, RecordDatum.signatureMat_lt_apply (C.tableCoupon f conj k) k.2 y x]
    exact hc _ _
  intro ρ
  show (TD.datum f conj).TwistedBy laws _ (conjugate _ _ (routeMat C f conj (C.tableCoupon f conj k)))
  rw [hm]
  intro x
  simp [conjugate]

variable (nodup : κ.names.Nodup) (rotIdx : Bool → Letter → Fin C.coupons)
  (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)
  (M : MoritaLines (TD.datum f conj) laws)

variable (T) in
/-- **The good letters of the strips**: the datum letters of the old names (Lemma 14.37: the far word of an
island strip is an interval of an old ribbon). -/
def coreGood (a : Fin (2 * κ.names.length)) : Prop := (untypedLetter a).1 ∈ T.oldLetters

variable {line} in
include nodup in
/-- A good letter is a line letter of the gate family. -/
theorem line_of_coreGood (lineOld : ∀ y : Letter, y.1 ∈ T.oldLetters → line (loD C f conj y) = true)
    {a : Fin (C.datum f conj).letters} (ha : coreGood T a) : line a = true := by
  rw [← EvenDatumCore.lo_untypedLetter C nodup a]
  exact lineOld _ ha

/-- **The laws of the gate family of the strips at the lifts** (Lemmas 14.24 and 14.37): the gates
keep the leg ports and are untwisted, a good letter is its own far letter, the leg ports do not move the lifts (the
rails of permutation one), a good letter and its dual move the lifts inversely (the mate law), the typed good letters
pass the line test, the dual of a typed good letter is its typed dual at the lift after it, and a typed letter
determines its letter and its lift. -/
theorem routeGateLaws (phys : ∀ sh, T.L.strand sh ∈ κ.names)
    (lineOld : ∀ y : Letter, y.1 ∈ T.oldLetters → line (loD C f conj y) = true)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA : ∀ sh, s (T.L.strand sh, true) = 1)
    (hlineOld : ∀ l (a : Fin (2 * κ.names.length)), coreGood T a →
      lineTest M ((routeLifted TD f conj s).lo l a) = true) :
    TypedGateLaws (R₀ := C.datum f conj) (routeLifted TD f conj s) (fun P => P ∈ legPorts C f conj T) (coreGood T)
      (lineTest M) (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀)
      (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T))
      (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀) := by
  have hσ : ∀ sh o, (routeLifted TD f conj s).σ (C.lo (T.L.strand sh, o)) = 1 := fun sh o => by
    rw [routeLifted_σ_lo (phys sh)]
    cases o
    · rw [show ((T.L.strand sh, false) : Letter) = ((T.L.strand sh, true).1, !(T.L.strand sh, true).2) from rfl,
        mate, hA, inv_one]
    · exact hA sh
  have hd : ∀ a : Fin (C.datum f conj).letters, coreGood T a → dualOf (C.datum f conj) line ℓ₀ a = dualAt a :=
    fun a ha => by
      show (C.datum f conj).dual (farOf line ℓ₀ a) = dualAt a
      rw [farOf_of_line (line_of_coreGood nodup lineOld ha)]
      rfl
  have hW : ∀ w : List (Fin (2 * κ.names.length)), (∀ j ∈ w, (routeLifted TD f conj s).σ j = 1) →
      wordPerm (routeLifted TD f conj s).σ w = 1 := by
    intro w hw
    induction w with
    | nil => rfl
    | cons j w ih =>
        rw [wordPerm_cons, ih fun j' hj' => hw j' (List.mem_cons_of_mem _ hj'), hw j List.mem_cons_self, one_mul]
  refine ⟨fun a P hP => portNext_leg (C.datum f conj) line ℓ₀ (legPorts C f conj T) hP a,
    fun a ha => farOf_of_line (line_of_coreGood nodup lineOld ha), fun P hP => ?_, fun a ha => ?_, hlineOld,
    fun l a ha => ?_, fun l l' a a' h => ?_, fun a Q => ?_⟩
  · apply hW
    simp only [legPorts, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;>
    · intro j hj
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
      simp only [enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact hσ _ _
  · rw [hd a ha]
    exact eq_inv_of_mul_eq_one_right (routeLifted_σ_dual' mate a)
  · rw [hd a ha]
    exact routeLifted_dual TD s mate l a
  · have hn : ∀ b : Fin (2 * κ.names.length), (untypedLetter b).1 ∈ κ.names := fun _ => List.getElem_mem _
    have h' := congrArg untypedLetter h
    change untypedLetter (TD.lo (typedLetter s (untypedLetter a) l)) =
      untypedLetter (TD.lo (typedLetter s (untypedLetter a') l')) at h'
    rw [untypedLetter_lo TD (typedName_mem V (hn a) _), untypedLetter_lo TD (typedName_mem V (hn a') _)] at h'
    simp only [typedLetter, Prod.mk.injEq] at h'
    obtain ⟨hx₁, hl⟩ := typedName_injective V h'.1
    have hx : untypedLetter a = untypedLetter a' := Prod.ext hx₁ h'.2
    have ha : a = a' := by
      rw [← EvenDatumCore.lo_untypedLetter C nodup a, ← EvenDatumCore.lo_untypedLetter C nodup a', hx]
    subst ha
    refine ⟨?_, rfl⟩
    split_ifs at hl
    · exact mul_left_cancel hl
    · exact hl
  · exact untwisted_of_forcedBy (good := RouteUntwisted TD C f conj s) (fun _ h => h) _
      (forcedBy_stripGate (routeUntwisted_cup mate) (routeUntwisted_cap mate)
        (fun sh z => routeUntwisted_rail (rotIn sh) (rotOut sh) (hσ sh true) z) a Q)

/-! ## The data of the island cores -/

variable (H : RouteCoupons κ (T := T) C)
  (chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (lab : IslandShape → ℕ) (NT : NodeTables (C.datum f conj).signature) (states : Set MacroState)

/-- **The data of the island cores of the table with the island cores at the lifts** (Lemmas 14.24 and 14.37): the label
tests of the kinds, the gate family of the enlarged strips with
the old letters as good letters, the strip entries as read gates of their far words, the entries forced at the typed
datum and determined by their datum words, the closure, local and leaf entries and the bound of the ports, given the
naturality at every lift of the coupons read by the entries, the lines of the typed old letters and the words `Zs` of
the leaves at the states. -/
def routeIslandCOf (old : ∀ x ∈ T.oldLetters, x ∈ κ.names) (phys : ∀ sh, T.L.strand sh ∈ κ.names)
    (lineOld : ∀ y : Letter, y.1 ∈ T.oldLetters → line (loD C f conj y) = true)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA : ∀ sh, s (T.L.strand sh, true) = 1)
    (clNames : ∀ sh ch u v, CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T) →
      v = [(T.L.strand sh, true), (T.L.strand sh, false)] → ∀ y ∈ u, y.1 ∈ κ.names)
    (hchart : ∀ l u v, chartAt l u v = none) (hstrip : ∀ sh u v, stripAt sh u v = none)
    (hcupN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b))
    (hcapN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b))
    (rotN : ∀ sh z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx sh z)))
    (oneN : ∀ j (hj : RouteCoupons.IsRail (κ := κ) j),
      RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (H.oneIdx j hj)))
    (dupN : ∀ j j' (hj : RouteCoupons.IsRail (κ := κ) j) (hj' : RouteCoupons.IsRail (κ := κ) j')
      (hjj : (RouteCoupons.nameLetterOf (κ := κ) j').1 = (RouteCoupons.nameLetterOf (κ := κ) j).1),
      RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)))
    (clN : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
      v = [(T.L.strand sh, true), (T.L.strand sh, false)] →
        RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (H.idx _ h)))
    (trN : ∀ x : Letter, x.1 ∈ T.oldLetters → ∀ N, RouteLiftNatural TD C f conj s laws B (H.tp f conj x N))
    (n₀ : ℕ) (hn₀ : n₀ ∈ T.oldLetters)
    (hlineOld : ∀ l (a : Fin (2 * κ.names.length)), coreGood T a →
      lineTest M ((routeLifted TD f conj s).lo l a) = true)
    (Zs : List Word)
    (hleaf : ∀ p ∈ states, ∀ (J : CExpr (C.datum f conj).signature) (q v : ℕ),
      SubAt (C.routeC f conj T rail (H.routeCoreTable f conj nodup chartAt
        (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) (dlAtOf C f conj T rotIdx rotIn rotOut)
        (H.clAtOf f conj lab) rail transportLabel stripAt (routeCoreOf T lab)) NT p) 0 0 J q v →
      isIslandC (coreCloseL (routeCoreOf T lab)) J = true →
        LeafNodesAt (coreLeafL (routeCoreOf T lab)) Zs (compressWords drawingProg drawingAddr p) J) :
    RouteIslandC C TD f conj s laws B M rail
      (H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
        (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt (routeCoreOf T lab))
      T NT states where
  closeL := coreCloseL (routeCoreOf T lab)
  localL := coreLocalL (routeCoreOf T lab)
  stripL := coreStripL (routeCoreOf T lab)
  leafL := coreLeafL (routeCoreOf T lab)
  strip_disj := coreStrip_disj _
  leaf_disj := coreLeaf_disj _
  far := farOf line ℓ₀
  dualL := dualOf (C.datum f conj) line ℓ₀
  nextPort := portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T)
  gate := stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀
  leg P := P ∈ legPorts C f conj T
  good := coreGood T
  ℓ₀ := (routeLifted TD f conj s).lo 1 (C.lo (n₀, false))
  line_ℓ₀ := hlineOld 1 _ (by
    show (untypedLetter (C.lo (n₀, false))).1 ∈ T.oldLetters
    rw [untypedLetter_lo C (old _ hn₀)]
    exact hn₀)
  gateLaws := routeGateLaws nodup rotIdx rotIn rotOut line ℓ₀ M phys lineOld mate hA hlineOld
  gateForced a Q := liftForced_stripGate hcupN hcapN rotN a Q
  stripOf := coreStripOf (loD C f conj) (routeCoreOf T lab)
  strip l us vs e' hl he := by
    obtain ⟨W, hW, hv, rfl⟩ := routeCoreTable_strip H chartAt (dlAtOf C f conj T rotIdx rotIn rotOut)
      (H.clAtOf f conj lab) rail transportLabel stripAt (routeCoreOf T lab) l us vs e' hl he
    refine ⟨W, ?_, hW, routeCoreTable_strip_port H chartAt (dlAtOf C f conj T rotIdx rotIn rotOut)
      (H.clAtOf f conj lab) rail transportLabel stripAt (routeCoreOf T lab) l us vs _ hl he, hv, rfl⟩
    have hold := routeCoreTable_strip_old H chartAt (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab)
      rail transportLabel stripAt (routeCoreOf T lab) hl he
    obtain ⟨sh, hs⟩ : ∃ sh, routeCoreOf T lab l = some (.sl sh) := by
      unfold coreStripL at hl
      split at hl
      · rename_i s' hs'
        exact ⟨s', hs'⟩
      · exact absurd hl (by simp)
    simp only [coreStripOf, hs, Option.some.injEq] at hW
    subst hW
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    show (untypedLetter (C.lo y)).1 ∈ T.oldLetters
    rw [untypedLetter_lo C (old _ (hold y hy))]
    exact hold y hy
  forced l us vs e' he := H.routeCoreTable_forcedRBy f conj nodup rail transportLabel stripAt chartAt
    (good := RouteLiftNatural TD C f conj s laws B) hcupN hcapN rotN oneN dupN clN trN
    (fun sh u v e h => by rw [hstrip] at h; cases h) (fun l' u v e h => by rw [hchart] at h; cases h) l us vs e' he
  datumWords := H.routeCoreTable_datumWords f conj nodup rail transportLabel stripAt chartAt old clNames hchart hstrip
  closed := H.routeCoreTable_closed f conj nodup rail transportLabel stripAt chartAt hchart hstrip
  locals := coreLocals T κ lab
  locals_mem l us vs e' hl he := mem_coreLocals H f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) lab l us vs e' hl fun k hk => by
    rw [H.routeCoreTable_of_some f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk] at he
    exact he
  Zs := Zs
  leafEntries := coreLeafEntries T lab Zs
  leafEntries_mem l us vs e' hl he hZ := mem_coreLeafEntries H f conj nodup
      (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) (dlAtOf C f conj T rotIdx rotIn rotOut) lab Zs l us vs e' hl (fun k hk => by
    rw [H.routeCoreTable_of_some f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk] at he
    exact he) hZ
  K := coreK Zs
  one_le_K := one_le_coreK Zs
  K_leg P hP := by
    have h3 : P.length = 3 := by
      simp only [legPorts, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> simp [legW, enlargedLegWord]
    unfold coreK
    omega
  K_leaf := coreK_leaf Zs
  hout l us vs e' hl he := coreK_out H f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) lab Zs l us vs e' hl fun k hk => by
    rw [H.routeCoreTable_of_some f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk] at he
    exact he
  leafWords := hleaf

end Generic

/-! ## The island cores of the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The letter transport through an old letter of a letter that is no bank current is zero** (Lemma 14.24: a
transport key whose current is no current carries the zero tensor; Lemma 14.13), read at the canonical name of the
current. -/
theorem routeTransIdx_zero (x : Letter) (hx : x.1 ∈ (routeTable X R).oldLetters) (M : ℕ)
    (hM : canonName (routeKeyData X R).names M ∉ (routeLetters X).bankLetterList) (o i : List ℕ) :
    (routeDatumAt X R).couponTable ((routeCouponsAt X R).transIdx x M) o i = 0 := by
  rw [RouteCoupons.transIdx_table, show canonLetter (routeKeyData X R).names x = x from
    Prod.ext (canonName_of_mem (routeNames_old X R _ hx)) rfl]
  set N := canonName (routeKeyData X R).names M
  have hL : N ∉ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR)
      false :=
    fun ⟨A, hA⟩ => hM ((routeLetters X).mem_bankLetterList.mpr ⟨false, A, hA⟩)
  have hR : N ∉ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR)
      true :=
    fun ⟨A, hA⟩ => hM ((routeLetters X).mem_bankLetterList.mpr ⟨true, A, hA⟩)
  change (routeTable X R).alphabet.coupon (routeTable X R).transportLabel ([x] ++ [(N, false)])
    ((trW (routeLetters X).letterTr [x] N, false) :: [x]) o i = 0
  rw [routeTransport_coupon X R [x] N]
  rcases o with _ | ⟨n, _ | ⟨a', o'⟩⟩ <;> rcases i with _ | ⟨a, i'⟩ <;>
    simp [tableTransportFold, trW, EvenTableLetters.letterTransportEntry,
      (routeLetters X).letterBeta_of_not_mem x N hL hR]

/-- **Every letter transport of the route through an old letter is natural at the typed datum at every lift**
(Lemmas 14.13 and 14.24): read at the canonical name of the current, a bank current by the gate data of
its transport, any other name by its zero entries. -/
theorem routeTD_tp_liftNatural {f : ℂ → (routeLetters X).K.K}
    {conj : (routeLetters X).K.K →+* (routeLetters X).K.K} {laws : ((routeTD X R).datum f conj).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X R).datum f conj).Reg ((routeTD X R).datum f conj).Reg (routeLetters X).K.K}
    (hB1 : B 1 = 1) (hf : ∀ z ∈ (routeDatumAt X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z) (x : Letter)
    (hx : x.1 ∈ (routeTable X R).oldLetters) (M : ℕ) :
    RouteLiftNatural (κ := routeKeyData X R) (routeTD X R) (routeDatumAt X R) f conj
      (tablePerm D DL DR C X.fixed X.finite) laws B ((routeCouponsAt X R).tp f conj x M) := by
  by_cases hM : canonName (routeKeyData X R).names M ∈ (routeLetters X).bankLetterList
  · have htp : (routeCouponsAt X R).tp f conj x M =
        (routeCouponsAt X R).tp f conj x (canonName (routeKeyData X R).names M) := by
      rw [RouteCoupons.tp_canon (routeCouponsAt X R) f conj x M, show canonLetter (routeKeyData X R).names x = x from
        Prod.ext (canonName_of_mem (routeNames_old X R _ hx)) rfl]
    rw [htp]
    exact routeTD_transport_liftNatural X R hB1 hf hfT x hx _ hM
  · exact routeLiftNatural_of_zero hf _ (routeTransIdx_zero X R x hx M hM)

/-- **The input of a closure onto the two rails of a shore is a letter of the names** (Lemma 14.37): the dual of a
bank current. -/
theorem routeClosure_names (sh : Bool) (ch : ℕ) (u v : Word)
    (h : CouponKey.occ ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand sh) 0 ch)) u v ∈
      (routeKeyData X R).keys (T := routeTable X R))
    (hv : v = [((routeTable X R).L.strand sh, true), ((routeTable X R).L.strand sh, false)]) :
    ∀ y ∈ u, y.1 ∈ (routeKeyData X R).names := by
  obtain ⟨M, rfl, -⟩ := routeClosure_key X R h hv
  intro y hy
  rw [List.mem_singleton] at hy
  subst hy
  exact routeNames_old X R _ ((routeLetters X).bankKey_mem sh M)

/-- **The data of the island cores of the route at the lifts** (Lemmas 14.24 and 14.37): the data of the table with the
island cores of the table side of the route, with no chart and
no strip entry beside the island cores, given the lines of the typed old letters and the words `Zs` of the leaves at
the states. -/
def routeIslandC
    {laws : ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Reg ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Reg (routeLetters X).K.K}
    (hB1 : B 1 = 1)
    (M : MoritaLines ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) laws)
    (hlineOld : ∀ l (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)),
      coreGood (routeTable X (routeTyping X)) a →
        lineTest M ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)).lo l a) = true)
    (states : Set MacroState) (Zs : List Word)
    (hleaf : ∀ p ∈ states, ∀ (J : CExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).signature) (q v : ℕ),
      SubAt ((routeDatumAt X (routeTyping X)).routeC (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
        (routeTableSide X).NT p) 0 0 J q v →
      isIslandC (coreCloseL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          J = true →
        LeafNodesAt (coreLeafL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          Zs (compressWords drawingProg drawingAddr p) J) :
    RouteIslandC (routeDatumAt X (routeTyping X)) (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite) laws B M (routeRail X)
      (routeTableSide X).table (routeTable X (routeTyping X)) (routeTableSide X).NT states :=
  routeIslandCOf (routeNames_nodup X (routeTyping X)) (routeRotIdx X (routeTyping X)) (route_rot_in X (routeTyping X))
    (route_rot_out X (routeTyping X)) (routeLine X (routeTyping X))
    ((routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false)) M
    (routeCouponsAt X (routeTyping X))
    (routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeRail X) (routeTable X (routeTyping X)).transportLabel
    (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeTable X (routeTyping X)).islandLabel (routeTableSide X).NT states (routeNames_old X (routeTyping X))
    (fun sh => (routeStrand_names X (routeTyping X) sh).1) (routeLine_old X (routeTyping X))
    (tablePerm_dual D DL DR C X.fixed X.finite)
    (fun sh => tablePerm_of_not_old X (routeStrand_names X (routeTyping X) sh).2 true)
    (routeClosure_names X (routeTyping X)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (routeLiftNatural_datumCup (tablePerm_dual D DL DR C X.fixed X.finite) hB1
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)))
    (routeLiftNatural_datumCap (tablePerm_dual D DL DR C X.fixed X.finite) hB1
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)))
    (routeTD_rot_liftNatural X (routeTyping X) hB1 (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)))
    (routeTD_one_liftNatural X (routeTyping X) hB1 (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)))
    (routeTD_dup_liftNatural X (routeTyping X) hB1 (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)))
    (fun _ _ _ _ h hv => routeTD_close_liftNatural X (routeTyping X) hB1 (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)) h hv)
    (routeTD_tp_liftNatural X (routeTyping X) hB1 (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)))
    0 (List.mem_range.mpr (routeOldLetters_pos X)) hlineOld Zs hleaf

end Route

end SymPlGH.Record.Direct
