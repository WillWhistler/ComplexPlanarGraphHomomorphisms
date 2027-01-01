module

public import SymPlGH.Paper.Section14PlusWrapCrossNilGate
public import SymPlGH.Even.Direct.Route.RouteLiftedInputs
public import SymPlGH.Paper.Section14PlusWrapCrossNilVal
public import SymPlGH.Paper.Section14PlusKeyTopSlots

/-!
# The top label at the key of a crossing wrap by the empty string (Lemma 14.51 with no letter)

The top label of the expansion of a crossing wrap by the empty string is the top label of the wrapped disc when the
gate carries the label `1` (`top_wrapYE_nil`): the identities of the port and of the empty string, the colour snakes
and their composites carry `1` at consistent labels (`forced_of_plainPass`, `top_eq_one_of_valOne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Forced

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A plain expression is forced**: its coupons pass the reference, so they are natural, and it has no reader. -/
theorem forced_of_plainPass : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v),
    Expr.PlainPass R e → Forced R laws e
  | _, _, .coupon k, h => naturalCoupon_of_passes laws k h
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => ⟨forced_of_plainPass f h.1, forced_of_plainPass g h.2⟩
  | _, _, .tensor f g, h => ⟨forced_of_plainPass f h.1, forced_of_plainPass g h.2⟩

end Forced

section TopNil

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}

theorem top_castSource_inv {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h e)) :
    Expr.top (SymPlGH.Record.Direct.castSource h e) ℓ = Expr.top e (castSourceLabInv h e ℓ) := by
  subst h; rfl

theorem consistent_castSource_inv (ρ : H) {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h e))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (SymPlGH.Record.Direct.castSource h e) ℓ) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e (castSourceLabInv h e ℓ) := by
  subst h; exact hc

variable (laws T mat A act) in
/-- **The top label of the expansion of a crossing wrap by the empty string is that of the wrapped disc** when the
identity of the port beside the cup and the crossings carry the label `1`, at lift-consistent labels. -/
theorem top_wrapYE_nil (hA : TwistLaws R A act) (ρ : H) {wP wP' Cw u w : List (Fin n)} (eP : Expr S wP wP')
    (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ []) ([] ++ u)) (Y : Expr S u w)
    (h₁ : (wP' ++ []) ++ [] = wP' ++ Cw)
    (μ : Expr.Labels R.Perms readers (wrapYE eP cupE (idsE []) (idsE []) chiE Y h₁))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (wrapYE eP cupE (idsE []) (idsE []) chiE Y h₁) μ)
    (hP : Expr.top (Expr.tensor eP cupE) μ.2.1 = 1)
    (hχ : Expr.top chiE (castSourceLabInv h₁ _ μ.2.2).2.1.2.1 = 1) :
    Expr.top (wrapYE eP cupE (idsE []) (idsE []) chiE Y h₁) μ = Expr.top Y (wrapYInner μ) := by
  obtain ⟨-, hc2, h3⟩ := hc
  change μ.1 = _
  rw [h3, hP, RecordDatum.act_one_right laws hA, mul_one, top_castSource_inv]
  have hc2' := consistent_castSource_inv ρ h₁ _ μ.2.2 hc2
  obtain ⟨c1, c2, e3⟩ := hc2'
  change (castSourceLabInv h₁ _ μ.2.2).1 = _
  rw [e3]
  obtain ⟨-, d2, e4⟩ := c1
  have hids : ∀ (ρ' : H) (ℓ : Expr.Labels R.Perms readers (idsE (S := S) [])),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ' (idsE (S := S) []) ℓ →
        Expr.top (idsE (S := S) []) ℓ = 1 := fun _ ℓ h => h
  have htens : Expr.top (Expr.tensor chiE (idsE (S := S) [])) (castSourceLabInv h₁ _ μ.2.2).2.1 = 1 := by
    change (castSourceLabInv h₁ _ μ.2.2).2.1.1 = 1
    rw [e4, hχ, hids _ _ d2, RecordDatum.act_one_right laws hA, mul_one]
  rw [htens, RecordDatum.act_one_right laws hA, mul_one, top_castSource_inv]
  have c2' := consistent_castSource_inv ρ _ _ _ c2
  obtain ⟨f1, f2, e5⟩ := c2'
  change (castSourceLabInv _ _ (castSourceLabInv h₁ _ μ.2.2).2.2).1 = _
  rw [e5, hids _ _ f1, one_mul]
  obtain ⟨-, g2, e6⟩ := f2
  change act _ (castSourceLabInv _ _ (castSourceLabInv h₁ _ μ.2.2).2.2).2.2.1 = _
  rw [e6, hids _ _ g2, RecordDatum.act_one_right laws hA, mul_one, nodeTwist_self, RecordDatum.one_act laws hA]
  rfl

end TopNil

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record



open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth


/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)


variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    ClosedTextOn X ws c → ℕ → Bool)




theorem top_congr_heq {u v u' v' : List (Fin (𝐔).letters)} {S' : CouponSignature (𝐔).letters}
    {e : Expr S' u v} {e' : Expr S' u' v'} (hu : u = u') (hv : v = v') (h : HEq e e')
    {ℓ : Expr.Labels 𝐏 (𝐫𝐝) e} {ℓ' : Expr.Labels 𝐏 (𝐫𝐝) e'} (hl : HEq ℓ ℓ') : Expr.top e ℓ = Expr.top e' ℓ' := by
  subst hu hv
  cases h
  cases hl
  rfl

set_option maxHeartbeats 32000000 in
/-- **The top label at the key of a crossing wrap by the empty string, at a closed text, on the route domain** (Lemma
14.51 with no letter): at a key of the list of the fold of `Δ` whose disc is the crossing wrap `.wrap p [] χ da`, at a
tuple naming the labels `ℓ` whose codes lie in the route domain, the gate carrying the label `1`
(`plusKey_cross_top_slots_on`), the top label of the key is that of the key of `da` at the position followed by
`wrapSteps`, at the same lift and station. -/
theorem plusKeyDiscSumOn_crossNil_top_rd {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hk : k.1 = .wrap p [] chi da) (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi [])
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).top ℓ =
      (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t (da, k.2.1 ++ wrapSteps, k.2.2.1, k.2.2.2)
        (words := words)).top ℓ := by
  have hd0 := hex.choose_spec
  have he := hd0.1
  change CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
    (flatten (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) = _ at he
  rw [hk] at he
  subst hws
  obtain ⟨wP, wP', Cw, up, vd, eP, cupE, chiE, ed, pd, h₁, hD, hP, hC, hχ, hE⟩ :=
    plusCross_expand X (routeTyping X) (concExtra X) (concreteCat X) r₀.program p [] chi (by simp) da he
  rw [plusKeyDiscSumOn_top_of X hid frZ dfl _ hex hz]
  have hdisc0 := hd0.2
  generalize hex.choose = d at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  simp only at hE
  cases hE
  obtain ⟨pP, hP⟩ := hP
  obtain ⟨pC, hC⟩ := hC
  have hP0 := expandVars_idPorts_vars (concreteCat X) _ _ _ hP
  have hC0 := expandVars_cupPorts_vars (concreteCat X) _ _ _ hC
  subst hP0 hC0
  have hdisc : DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) []))
      (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [])) chiE ed h₁) dlab 1 t.E
      (plusRootLab _ t.hE (hid r₀ t)) k.2.1 dW dob (leftLift (𝐓𝐋𝐔).σ dW 1) := hdisc0
  -- the key of the wrapped disc
  let d' : PlusDiscAtDataOn X r₀ t :=
    ⟨up, vd, ed, pd, ([] ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) []) ++ dW,
      (0 + 1 + (1 + Expr.arity (idsE (S := (𝐔).signature) (bandLeftW (𝐥𝐨) []))) +
        (1 + Expr.arity (Expr.tensor chiE (idsE (S := (𝐔).signature) (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [])))) +
        (1 + Expr.arity (Expr.tensor eP cupE))) + dob,
      fun z => wrapYInner (dlab z)⟩
  have hd' : d'.Valid (hid r₀ t) (da, k.2.1 ++ wrapSteps, k.2.2.1, k.2.2.2) := by
    refine ⟨hD, ?_⟩
    have h := (wrapYInnerAt (R := 𝐓𝐃) (𝐓𝐋𝐔).σ eP cupE (idsE _) (idsE _) chiE ed h₁ dlab
      (leftLift (𝐓𝐋𝐔).σ dW 1)).trans hdisc
    rw [h.lift] at h
    exact h
  have hex' : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (da, k.2.1 ++ wrapSteps, k.2.2.1, k.2.2.2) :=
    ⟨d', hd'⟩
  rw [plusKeyDiscSumOn_top_of X hid frZ dfl _ hex' hz, plusDiscAt_valid_unique_on X hex'.choose_spec hd']
  show Expr.top (wrapYE eP cupE (idsE _) (idsE _) chiE ed h₁) (dlab z) = Expr.top ed (wrapYInner (dlab z))
  -- consistency of the expansion with its readers replaced, read with mirrors
  obtain ⟨hρ, -⟩ := plusKey_discAt_lift_front_on X rfl (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hc0 := plusDiscAt_drop_consistent_routeDom (hE := t.hE) (hid r₀ t) hdom hdisc (fun i => (plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ((concreteCat X).plusProgram r₀.program) c) (i + dob))
  rw [hρ] at hc0
  have hc1 := plus_consistent_eq_heq X (toMirrors_dropReads_wrapYE X _ eP cupE chiE ed h₁) _ _
    (labelsToMirrors_dropLab_wrapYE_heq X _ eP cupE chiE ed h₁ _) _ hc0
  obtain ⟨hT1, hT2⟩ := plusKey_cross_top_slots_on X rfl hv hR hmem hk hshape hdisc z
    (fun i => (plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program
      ((concreteCat X).plusProgram r₀.program) c) (i + dob))
  have hL : Expr.top (wrapYE eP cupE (idsE _) (idsE _) chiE ed h₁) (dlab z) =
      Expr.top (plusCrossEM X (fun i => (plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ((concreteCat X).plusProgram r₀.program) c) (i + dob)) eP cupE chiE ed h₁)
        (plusCrossLabM X (fun i => (plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ((concreteCat X).plusProgram r₀.program) c) (i + dob)) eP cupE chiE ed h₁ (dlab z)) := by
    rw [← top_dropLab (fun i => (plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ((concreteCat X).plusProgram r₀.program) c) (i + dob)), ← Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx
      (𝐔).input_embedIdx (𝐔).output_embedIdx]
    exact top_congr_heq X rfl rfl (heq_of_eq (toMirrors_dropReads_wrapYE X _ eP cupE chiE ed h₁))
      (labelsToMirrors_dropLab_wrapYE_heq X _ eP cupE chiE ed h₁ _)
  rw [hL]
  refine (top_wrapYE_nil (𝐥𝐰) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (plusTwist_lawsAct X (routeTyping X) (concExtra X)) k.2.2.1
    _ _ _ _ h₁ _ hc1 hT1 hT2).trans ?_
  have hin : wrapYInner (plusCrossLabM X (fun i => (plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ((concreteCat X).plusProgram r₀.program) c) (i + dob)) eP cupE chiE ed h₁ (dlab z)) =
      (𝐔).labelsToMirrors _ (dropLab (fun i => (plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ((concreteCat X).plusProgram r₀.program) c) (i + cbOffD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [])
        eP cupE chiE + dob)) ed (wrapYInner (dlab z))) :=
    (wrapYInner_wrapYEMap _ _ _ _ _ _ _).trans (congrArg _ (wrapYInner_wrapYEMap _ _ _ _ _ _ _))
  refine (congrArg (fun l => Expr.top (cbPartD X (Rd := bandRightW (fun x => 𝐥𝐨 (dualLetter x)) [])
    (fun i => (plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program
      ((concreteCat X).plusProgram r₀.program) c) (i + dob)) eP cupE chiE ed) l) hin).trans ?_
  exact (Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ _).trans
    (top_dropLab _ _ _)

end SymPlGH.Paper.Section14Record
