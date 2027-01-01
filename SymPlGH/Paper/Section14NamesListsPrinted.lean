module

public import SymPlGH.Paper.Section14NamesFull
public import SymPlGH.Paper.Section14DiscRule3
public import SymPlGH.Paper.Section14RingExpansion
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSGateLaws
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandsCouponsIn
public import SymPlGH.Paper.Section14RecordPlusDatumForcedTwist
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTableT
public import SymPlGH.Evaluation.Odd.Record.LegCopies

/-!
# The lists of the printed discs of the expansion (Lemma 14.45 (NR3))

The ordinary expansion and its image in the signature with mirrors have
the same matrices at kept coupons. Each entry of the crossing and transport
table and each inserted cup and cap keeps its shift and is natural at every lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Section14Record SymPlGH.Paper.Names SymPlGH.Paper.StepsDiscs
open scoped BigOperators Kronecker

section Generic

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {S S' : CouponSignature n}
  (T : LiftedLetters R n H) (laws : R.Laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K)

theorem passesLists_readLayer : ∀ {u v : List (Fin n)} (e : Expr S u v),
    Expr.IsReadLayer e → PassesLists T laws mat A e
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp _ _, h => h.elim
  | _, _, .tensor e g, h => ⟨passesLists_readLayer e h.1, passesLists_readLayer g h.2⟩

private theorem passesLists_cast {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (e : Expr S u v) (he : PassesLists T laws mat A e) :
    PassesLists T laws mat A (hv ▸ hu ▸ e : Expr S u' v') := by
  subst hu hv
  exact he

theorem passesLists_mapSig (f : Fin S'.coupons → Fin S.coupons)
    (hin : ∀ k, S.input (f k) = S'.input k) (hout : ∀ k, S.output (f k) = S'.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S' u v),
      CouponsAll (fun k => PassesLists T laws mat A (Expr.coupon (S := S) (f k))) e →
      PassesLists T laws mat A (Expr.mapSig f hin hout e)
  | _, _, .coupon k, h => passesLists_cast T laws mat A (hin k) (hout k) (.coupon (f k)) h
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp e g, h => ⟨passesLists_mapSig f hin hout e h.1, passesLists_mapSig f hin hout g h.2⟩
  | _, _, .tensor e g, h => ⟨passesLists_mapSig f hin hout e h.1, passesLists_mapSig f hin hout g h.2⟩

theorem passesLists_couponCast (k : Fin S.coupons) {u v : List (Fin n)}
    (hin : S.input k = u) (hout : S.output k = v)
    (h : PassesLists T laws mat A (Expr.coupon (S := S) k)) :
    PassesLists T laws mat A (Expr.couponCast k hin hout) := by
  subst hin hout
  exact h

theorem passesLists_loopCup (K : LoopCaps R laws T S mat A) (a : Fin n) :
    PassesLists T laws mat A (K.cupE a) := by
  refine passesLists_couponCast T laws mat A _ _ _ ⟨?_, K.cup_natural a⟩
  rw [K.cup_input, K.cup_output, wordPerm_cons, wordPerm_cons, wordPerm_nil, one_mul, K.sigma_dual]

theorem passesLists_loopCap (K : LoopCaps R laws T S mat A) (a : Fin n) :
    PassesLists T laws mat A (K.capE a) := by
  refine passesLists_couponCast T laws mat A _ _ _ ⟨?_, K.cap_natural a⟩
  rw [K.cap_input, K.cap_output, wordPerm_cons, wordPerm_cons, wordPerm_nil, one_mul, K.sigma_dual]

private theorem lists_tables_true : ∀ c : CExpr S, c.TablesAll (fun _ _ _ => True)
  | .comp a b => ⟨lists_tables_true a, lists_tables_true b⟩
  | .tensor a b => ⟨lists_tables_true a, lists_tables_true b⟩
  | .occ _ | .read _ | .identity _ | .select _ | .table _ _ _ | .cup _ | .cap _ => trivial

private theorem lists_occs_of_none (p : Fin S.coupons → Prop) :
    ∀ c : CExpr S, c.OccsAll (fun _ => False) → c.OccsAll p
  | .comp a b, h => ⟨lists_occs_of_none p a h.1, lists_occs_of_none p b h.2⟩
  | .tensor a b, h => ⟨lists_occs_of_none p a h.1, lists_occs_of_none p b h.2⟩
  | .occ _, h => h.elim
  | .read _, _ | .identity _, _ | .select _, _ | .table _ _ _, _ | .cup _, _ | .cap _, _ => trivial

private theorem lists_no_occ_of_forced :
    ∀ c : CExpr S, c.Forced → c.OccsAll (fun _ => False)
  | .comp a b, h => ⟨lists_no_occ_of_forced a h.1, lists_no_occ_of_forced b h.2⟩
  | .tensor a b, h => ⟨lists_no_occ_of_forced a h.1, lists_no_occ_of_forced b h.2⟩
  | .occ _, h => h.elim
  | .read _, _ | .identity _, _ | .select _, _ | .table _ _ _, _ | .cup _, _ | .cap _, _ => trivial

theorem passesLists_stringCup (K : LoopCaps R laws T S mat A) :
    ∀ U : List (Fin n), PassesLists T laws mat A (stringCup K U)
  | [] => trivial
  | a::U => ⟨passesLists_loopCup T laws mat A K a, trivial, passesLists_stringCup K U, trivial⟩

theorem passesLists_stringCap (K : LoopCaps R laws T S mat A) :
    ∀ U : List (Fin n), PassesLists T laws mat A (stringCap K U)
  | [] => trivial
  | a::U => ⟨⟨trivial, passesLists_stringCap K U, trivial⟩, passesLists_loopCap T laws mat A K a⟩

theorem passesLists_pairing (K : LoopCaps R laws T S mat A) (L₀ R₀ U : List (Fin n)) :
    PassesLists T laws mat A (pairingE K L₀ R₀ U) :=
  ⟨trivial, passesLists_stringCap T laws mat A K U, trivial⟩

theorem passesLists_readCupE (K : LoopCaps R laws T S mat A) (a : Fin n) :
    PassesLists T laws mat A (readCupE K a) :=
  ⟨passesLists_loopCup T laws mat A K a, passesLists_readLayer T laws mat A _ (isReadLayer_readsOn _)⟩

/-- The identity legs of (C1) may also carry readers. -/
def C1FrontReads : ∀ {u v : List (Fin n)}, C1Front S u v → Prop
  | _, _, .disc _ _ => True
  | _, _, .leg E => Expr.IsReadLayer E
  | _, _, .tensor F G => C1FrontReads F ∧ C1FrontReads G

theorem c1LegsPass_of_reads : ∀ {u v : List (Fin n)} (F : C1Front S u v),
    C1FrontReads F → C1LegsPass T laws mat A F
  | _, _, .disc _ _, _ => trivial
  | _, _, .leg E, h => passesLists_readLayer T laws mat A E h
  | _, _, .tensor F G, h => ⟨c1LegsPass_of_reads F h.1, c1LegsPass_of_reads G h.2⟩

end Generic

section Lists

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {S : CouponSignature n}
  {T : LiftedLetters R n H} {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))}
  (laws : R.Laws) {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (hτ : SlotTwist T A act readers hreaders τ)
include hτ

/-- The construction (C2) also works when the whole gate is a single expression. -/
theorem slotListAt_gate (ρ : H) {P Xw P' F' Xd : List (Fin n)} (gate : Expr S P (Xw ++ (P' ++ Xd)))
    (Δ' : Expr S P' F') (μ : Expr.Labels R.Perms readers gate) (μ' : Expr.Labels R.Perms readers Δ')
    (g₀ g₂ gX g₃ gXd : R.Perms) (hp : PassesLists T laws mat A gate)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp gate (Expr.tensor (Expr.id Xw) (Expr.tensor Δ' (Expr.id Xd))))
      (g₀, μ, (g₂, gX, (g₃, μ', gXd)))) :
    slotListAt τ T.σ ρ (Expr.comp gate (Expr.tensor (Expr.id Xw) (Expr.tensor Δ' (Expr.id Xd))))
        (g₀, μ, (g₂, gX, (g₃, μ', gXd))) = slotListAt τ T.σ (leftLift T.σ Xd ρ) Δ' μ' := by
  obtain ⟨hcc, ⟨hX, ⟨hΔ, hXd, e₃⟩, e₂⟩, e₀⟩ := hc
  rw [slotListAt_comp hτ ρ gate (Expr.tensor (Expr.id Xw) (Expr.tensor Δ' (Expr.id Xd)))
    (g₀, μ, (g₂, gX, (g₃, μ', gXd))) e₀]
  rw [slotListAt_eq_one_of_passes laws hτ ρ gate μ hp hcc, mul_one]
  rw [slotListAt_tensor hτ ρ (Expr.id Xw) (Expr.tensor Δ' (Expr.id Xd)) (g₂, gX, (g₃, μ', gXd)) e₂]
  rw [slotListAt_id hτ _ Xw gX hX, one_mul]
  rw [slotListAt_tensor hτ ρ Δ' (Expr.id Xd) (g₃, μ', gXd) e₃]
  rw [slotListAt_id hτ ρ Xd gXd hXd, mul_one]

/-- Change the parentheses of the middle word, including in the labels. -/
theorem slotListAt_front_cast (ρ : H) {P P' F' Z V : List (Fin n)} (h : P' ++ Z = V)
    (c : Expr S P V) (Δ' : Expr S P' F')
    (μc : Expr.Labels R.Perms readers c) (μ' : Expr.Labels R.Perms readers Δ') (g g₁ gZ : R.Perms)
    (hp : PassesLists T laws mat A c)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp c (castIn h (Expr.tensor Δ' (Expr.id Z))))
      (g, μc, castInL h (Expr.tensor Δ' (Expr.id Z)) (g₁, μ', gZ))) :
    slotListAt τ T.σ ρ (Expr.comp c (castIn h (Expr.tensor Δ' (Expr.id Z))))
      (g, μc, castInL h (Expr.tensor Δ' (Expr.id Z)) (g₁, μ', gZ)) =
      slotListAt τ T.σ (leftLift T.σ Z ρ) Δ' μ' := by
  subst h
  exact slotListAt_c3_front laws hτ ρ c Δ' μc μ' g g₁ gZ hp hc

end Lists

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifts of the expansion. -/
local notation "𝐕" => ClassVariant D DL DR C
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The typed datum of the expansion. -/
local notation "𝐑𝐃" => plusTDatum X R ex
/-- The laws of the typed datum of the expansion. -/
local notation "𝐥𝐰" => plusTD_laws X R ex
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The signature of the expansion. -/
local notation "𝐒" => routeSignatureM (plusCore X R ex) 𝐟 𝐜
/-- The matrices of the coupons of the expansion. -/
local notation "𝐦" => routeMatM (plusCore X R ex) 𝐟 𝐜
/-- The twists of the expansion. -/
local notation "𝐀" => plusTwist X R ex
/-- The copy permutations of the lifts on the numbers. -/
local notation "𝛕" => plusTau X R ex
/-- The lifted readers of the expansion. -/
local notation "𝚯" => (𝐓𝐋𝐔).liftedReader 𝐫𝐝 𝐡𝐫
/-- The labelled terms of the expansion at a right lift. -/
local notation "𝐙" => twTerm 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯
/-- The lists of the nodes of the expansion at a right lift. -/
local notation "𝐋" => slotListAt 𝛕 (𝐓𝐋𝐔).σ
/-- The expressions of the expansion that pass the lists. -/
local notation "𝐏" => PassesLists 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀

local notation "R₊" => plusRD X R ex
local notation "m₊" => routeMat (plusCore X R ex) 𝐟 𝐜
local notation "G₊" => fun k => 𝐏 (Expr.coupon (S := 𝐒) ((R₊).embedIdx k))
local notation "mate₊" => tablePerm_dual D DL DR C X.fixed X.finite

/-- The unchanged coupons have the same matrix in the extended signature. -/
theorem plusPassesLists_embed (k : Fin (R₊).signature.coupons)
    (hu : wordPerm (𝐓𝐋𝐔).σ ((R₊).signature.input k) = wordPerm (𝐓𝐋𝐔).σ ((R₊).signature.output k))
    (hn : ∀ ρ, (𝐑𝐃).LiftNatural 𝐥𝐰 (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) m₊ 𝐀 ρ k) :
    (G₊) k := by
  refine ⟨?_, fun ρ => ?_⟩
  · rw [(R₊).input_embedIdx, (R₊).output_embedIdx, hu]
  · exact ((𝐓𝐋𝐔).liftNatural_congr (laws := 𝐥𝐰) (A := 𝐀) (S := (R₊).signature) (S' := 𝐒)
      m₊ 𝐦 ρ k ((R₊).embedIdx k) ((R₊).input_embedIdx k) ((R₊).output_embedIdx k)
      ((R₊).signatureMat_embedIdx k)).mpr (hn ρ)

/-- Crossings and transports of the actual table, including the read layer. -/
theorem plusLists_table_coupons (l : ℕ) (u v : Word)
    (e : OExpr (R₊).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))
    (he : plusTableT X R ex l u v = some e) : CouponsAll (G₊) e :=
  couponsAll_of_forcedRBy e (plusTableT_forcedRBy_of X R ex
    (fun s c dir y hy h => plusPassesLists_embed X R ex _ (plusUntwisted_cross X R ex s c dir false y h)
      (plusCross_liftNatural X R ex s c dir y hy h))
    (fun a ha m hm => plusPassesLists_embed X R ex _ (plusTrans_untwisted X R ex a m hm)
      (plusTrans_liftNatural X R ex a ha m hm)) l u v e he)

theorem plusPassesLists_table (l : ℕ) (u v : Word)
    (e : OExpr (R₊).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))
    (he : plusTableT X R ex l u v = some e) : 𝐏 ((R₊).toMirrors e) :=
  passesLists_mapSig 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 (R₊).embedIdx (R₊).input_embedIdx (R₊).output_embedIdx e
    (plusLists_table_coupons X R ex l u v e he)

theorem plusLists_datumCup (b : Fin (R₊).letters) : (G₊) (datumCup (R₊) b) := by
  refine ⟨?_, routeLiftNaturalM_cup (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X)
    𝐥𝐰 𝐀 (mate₊) (plusTwist_lawsAct X R ex).one (plusCore_rangeSection X R ex)
    (plusTD_rangeSection X R ex) b⟩
  rw [(R₊).input_embedIdx, (R₊).output_embedIdx, datumCup_input, datumCup_output,
    wordPerm_cons, wordPerm_cons, wordPerm_nil, one_mul]
  exact (mul_eq_one_comm.mp (routeLifted_σ_mul_dualAt (plusTD X R ex) 𝐟 𝐜 (routePerm X) (mate₊) b)).symm

theorem plusLists_datumCap (b : Fin (R₊).letters) : (G₊) (datumCap (R₊) b) := by
  refine ⟨?_, routeLiftNaturalM_cap (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X)
    𝐥𝐰 𝐀 (mate₊) (plusTwist_lawsAct X R ex).one (plusCore_rangeSection X R ex)
    (plusTD_rangeSection X R ex) b⟩
  rw [(R₊).input_embedIdx, (R₊).output_embedIdx, datumCap_input, datumCap_output,
    wordPerm_cons, wordPerm_cons, wordPerm_nil, one_mul]
  exact routeLifted_σ_mul_dualAt (plusTD X R ex) 𝐟 𝐜 (routePerm X) (mate₊) b

/-- In a compressed expression only explicit coupon occurrences need checking. -/
theorem plusPassesLists_of_expand (ws : WordProgram) (c : CExpr (R₊).signature)
    (ho : c.OccsAll (G₊)) {u v : List (Fin (R₊).letters)}
    {e : Expr (R₊).signature u v} {ps : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) ws c = some (⟨u, v, e⟩, ps)) :
    𝐏 ((R₊).toMirrors e) := by
  refine passesLists_mapSig 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 (R₊).embedIdx (R₊).input_embedIdx (R₊).output_embedIdx e ?_
  exact couponsAll_expandVars_of (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜))
    (fun _ => false) (plusTableT X R ex) (fun _ => True)
    (fun l w w' g _ hg => plusLists_table_coupons X R ex l w w' g hg)
    (plusLists_datumCup X R ex) (plusLists_datumCap X R ex) ws c ho (lists_tables_true c) he

/-- This includes arbitrary read and selection layers and needs no local naturality hypothesis. -/
theorem plusPassesLists_no_occ (ws : WordProgram) (c : CExpr (R₊).signature)
    (ho : c.OccsAll (fun _ => False)) {u v : List (Fin (R₊).letters)}
    {e : Expr (R₊).signature u v} {ps : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) ws c = some (⟨u, v, e⟩, ps)) :
    𝐏 ((R₊).toMirrors e) :=
  plusPassesLists_of_expand X R ex ws c (lists_occs_of_none _ c ho) he

theorem plusPassesLists_forced (ws : WordProgram) (c : CExpr (R₊).signature)
    (hc : c.Forced) {u v : List (Fin (R₊).letters)}
    {e : Expr (R₊).signature u v} {ps : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) ws c = some (⟨u, v, e⟩, ps)) :
    𝐏 ((R₊).toMirrors e) :=
  plusPassesLists_no_occ X R ex ws c (lists_no_occ_of_forced c hc) he

/-- The actual gate of every strip, including its rail crossings. -/
theorem plusPassesLists_stripGate (a : Fin (R₊).letters) (Q : List (Fin (R₊).letters)) :
    𝐏 ((R₊).toMirrors (plusStripGate X R ex a Q)) := by
  refine passesLists_mapSig 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 (R₊).embedIdx (R₊).input_embedIdx (R₊).output_embedIdx _ ?_
  refine couponsAll_of_forcedBy _ (forcedBy_stripGate (good := (G₊)) (plusLists_datumCup X R ex)
    (plusLists_datumCap X R ex) (fun sh z => ?_) a Q)
  exact plusPassesLists_embed X R ex _
    (plusOld_untwisted X R ex _ (routeUntwisted_rail (route_rot_in X R sh) (route_rot_out X R sh)
      (routeStrand_σ X R sh true) z))
    (plusRot_liftNat X R ex sh z)

/-- (C1) The local tensor and the fillings are arbitrary. The legs are identities or reader layers. -/
theorem plusLists_c1 (ρ : Equiv.Perm 𝐕) {u w v : List (Fin (R₊).letters)} (Λ' : Expr 𝐒 u w)
    (μΛ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Λ') (F : C1Front 𝐒 w v) (lab : F.Local 𝐫𝐝 (𝐑𝐃).Perms)
    (x : F.Filling 𝐫𝐝 (𝐑𝐃).Perms) (g : (𝐑𝐃).Perms) (hr : C1FrontReads F)
    (hne : 𝐙 ρ (Expr.comp Λ' (F.expr x)) (g, μΛ, F.labels lab x) ≠ 0) :
    𝐋 ρ (Expr.comp Λ' (F.expr x)) (g, μΛ, F.labels lab x) = (c1Lists 𝐓𝐋𝐔 𝛕 ρ F lab x).prod * 𝐋 ρ Λ' μΛ ∧
      (c1Lists 𝐓𝐋𝐔 𝛕 ρ F lab x).length = F.holes :=
  ⟨slotListAt_c1 𝐥𝐰 (plusSlotTwist X R ex) ρ Λ' μΛ F lab x g
    (c1LegsPass_of_reads 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 F hr) (plusConsistent_of_ne_zero X R ex ρ _ _ hne),
    length_c1Lists ρ F lab x⟩

local notation "line₊" => routeLine X R
local notation "far₊" => farOf line₊ (plusGateL₀ X R)
local notation "dual₊" => dualOf (R₊) line₊ (plusGateL₀ X R)
local notation "next₊" => portNext (R₊) line₊ (plusGateL₀ X R)
  (SymPlGH.Record.Direct.legPorts (plusCore X R ex) 𝐟 𝐜 (routeTable X R))
local notation "gate₊" => fun a Q => (R₊).toMirrors (plusStripGate X R ex a Q)

/-- (C2) No naturality or shift hypotheses are needed for the actual gate of the expansion. -/
theorem plusLists_c2 (ρ : Equiv.Perm 𝐕) (a : Fin (R₊).letters) (Q : List (Fin (R₊).letters))
    {F' : List (Fin (R₊).letters)} (Δ' : Expr 𝐒 (next₊ a Q) F')
    (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 ((gate₊) a Q)) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ')
    (g₀ g₂ gX g₃ gXd : (𝐑𝐃).Perms)
    (hne : 𝐙 ρ (Expr.comp ((gate₊) a Q)
      (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a]))))
      (g₀, μ, (g₂, gX, (g₃, μ', gXd))) ≠ 0) :
    𝐋 ρ (Expr.comp ((gate₊) a Q)
      (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a]))))
      (g₀, μ, (g₂, gX, (g₃, μ', gXd))) = 𝐋 (leftLift (𝐓𝐋𝐔).σ [dual₊ a] ρ) Δ' μ' :=
  slotListAt_gate 𝐥𝐰 (plusSlotTwist X R ex) ρ (Xw := [far₊ a]) (Xd := [dual₊ a])
    ((gate₊) a Q) Δ' μ μ' g₀ g₂ gX g₃ gXd (plusPassesLists_stripGate X R ex a Q)
    (plusConsistent_of_ne_zero X R ex ρ _ _ hne)


/-- (C2) If the same gate is displayed as a composite, either factor passes the lists.
This is the two-factor formulation of the names clause, with arbitrary labels on both factors. -/
theorem plusLists_c2_split (ρ : Equiv.Perm 𝐕) (a : Fin (R₊).letters) (Q : List (Fin (R₊).letters))
    {W F' : List (Fin (R₊).letters)} (c : Expr 𝐒 Q W)
    (χ : Expr 𝐒 W (List.append (α := Fin (R₊).letters) [far₊ a] (List.append (next₊ a Q) [dual₊ a])))
    (hgate : (gate₊) a Q = Expr.comp c χ) (Δ' : Expr 𝐒 (next₊ a Q) F')
    (μc : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 c) (μχ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 χ)
    (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (g₀ g₁ g₂ gX g₃ gXd : (𝐑𝐃).Perms)
    (hne : 𝐙 ρ (Expr.comp (Expr.comp c χ)
      (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a]))))
      (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd))) ≠ 0) :
    𝐋 ρ (Expr.comp (Expr.comp c χ)
      (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a]))))
      (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd))) = 𝐋 (leftLift (𝐓𝐋𝐔).σ [dual₊ a] ρ) Δ' μ' := by
  have hp : 𝐏 (Expr.comp c χ) := hgate ▸ plusPassesLists_stripGate X R ex a Q
  exact slotListAt_c2 𝐥𝐰 (plusSlotTwist X R ex) ρ (Xw := [far₊ a]) (Xd := [dual₊ a])
    c χ Δ' μc μχ μ' g₀ g₁ g₂ gX g₃ gXd hp.1 hp.2 (plusConsistent_of_ne_zero X R ex ρ _ _ hne)

local notation "K₊" => plusLoopCaps X R ex

/-- (C3) The bend disc itself, with an arbitrary string of nested cups. -/
theorem plusLists_c3_cup (ρ : Equiv.Perm 𝐕) (U : List (Fin (R₊).letters))
    (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (stringCup K₊ U)) (hne : 𝐙 ρ (stringCup K₊ U) μ ≠ 0) :
    𝐋 ρ (stringCup K₊ U) μ = 1 :=
  slotListAt_eq_one_of_passes 𝐥𝐰 (plusSlotTwist X R ex) ρ (stringCup K₊ U) μ
    (passesLists_stringCup 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 K₊ U) (plusConsistent_of_ne_zero X R ex ρ _ _ hne)

/-- (C3) Pairing consecutive parts of a front with the actual read layer and nested caps. -/
theorem plusLists_c3_pairing (ρ : Equiv.Perm 𝐕) {P : List (Fin (R₊).letters)}
    (L₀ R₀ U : List (Fin (R₊).letters)) (Δ' : Expr 𝐒 P (L₀ ++ (bendWord K₊ U ++ R₀)))
    (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ')
    (μp : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U)))
    (g : (𝐑𝐃).Perms)
    (hne : 𝐙 ρ (Expr.comp Δ' (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U))) (g, μ', μp) ≠ 0) :
    𝐋 ρ (Expr.comp Δ' (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U))) (g, μ', μp) = 𝐋 ρ Δ' μ' :=
  slotListAt_c3_pairing 𝐥𝐰 (plusSlotTwist X R ex) ρ Δ' (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U))
    μ' μp g ⟨passesLists_readLayer 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 _ (isReadLayer_readsOn _),
      passesLists_pairing 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 K₊ L₀ R₀ U⟩ (plusConsistent_of_ne_zero X R ex ρ _ _ hne)

/-- (C3) A wire bent to the right with precisely the expression and labels of Rule 3. -/
theorem plusLists_c3_front (ρ : Equiv.Perm 𝐕) {p F' : List (Fin (R₊).letters)}
    (a : Fin (R₊).letters) (Δ' : Expr 𝐒 (p ++ [(K₊).dual a]) F')
    (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ')
    (ℓR : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (readsOn (S := 𝐒) [(K₊).dual a, a]))
    (g g₁ : (𝐑𝐃).Perms)
    (hne : 𝐙 ρ (bendFrontE K₊ a Δ') (bendFrontEL K₊ a Δ' μ' ℓR g g₁) ≠ 0) :
    𝐋 ρ (bendFrontE K₊ a Δ') (bendFrontEL K₊ a Δ' μ' ℓR g g₁) = 𝐋 (leftLift (𝐓𝐋𝐔).σ [a] ρ) Δ' μ' :=
  slotListAt_front_cast 𝐥𝐰 (plusSlotTwist X R ex) ρ (List.append_assoc p [(K₊).dual a] [a])
    (Expr.tensor (Expr.id p) (readCupE K₊ a)) Δ' (1, 1, readCupEL K₊ a ℓR) μ' g g₁ 1
    ⟨trivial, passesLists_readCupE 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 K₊ a⟩
    (plusConsistent_of_ne_zero X R ex ρ _ _ hne)

/-- The reflected placement of the read cup. -/
abbrev plusMirrorCup (a : Fin (R₊).letters) (p : List (Fin (R₊).letters)) :
    Expr 𝐒 p ([(K₊).dual a] ++ ([a] ++ p)) :=
  Expr.tensor (u := []) (v := [(K₊).dual a, a]) (u' := p) (v' := p) (readCupE K₊ a) (Expr.id p)

/-- (C3) A wire bent to the left. Here the middle word agrees by reduction. -/
theorem plusLists_c3_mirror (ρ : Equiv.Perm 𝐕) {p F' : List (Fin (R₊).letters)}
    (a : Fin (R₊).letters) (Δ' : Expr 𝐒 ([a] ++ p) F')
    (μc : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (plusMirrorCup X R ex a p))
    (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (g g₁ gZ : (𝐑𝐃).Perms)
    (hne : 𝐙 ρ (Expr.comp (plusMirrorCup X R ex a p)
      (Expr.tensor (Expr.id [(K₊).dual a]) Δ')) (g, μc, (g₁, gZ, μ')) ≠ 0) :
    𝐋 ρ (Expr.comp (plusMirrorCup X R ex a p)
      (Expr.tensor (Expr.id [(K₊).dual a]) Δ')) (g, μc, (g₁, gZ, μ')) = 𝐋 ρ Δ' μ' :=
  slotListAt_c3_mirror 𝐥𝐰 (plusSlotTwist X R ex) ρ (Z := [(K₊).dual a]) (P' := [a] ++ p)
    (plusMirrorCup X R ex a p) Δ' μc μ' g g₁ gZ
    ⟨passesLists_readCupE 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 K₊ a, trivial⟩
    (plusConsistent_of_ne_zero X R ex ρ _ _ hne)

/-- The global slots of the typed datum of the expansion, the numbers. -/
local notation "𝐆𝐒" => Σ s, Fin ((plusTDatum X R ex).slots s)

/-- **Lemma 14.45 (Step 7: names)**, as printed, at the labelled diagram `D⁺`. (Preamble) At a leaf the wire of a
position is that of the number moved by the quotient of the offsets of its two gaps; the labels of a tuple of `Inv₀` at
the leaf, a bijection with values in the wires of their positions, are the list of exactly one renumbering, and the
edge of the leaf lies in the component of that renumbering. (NR1) The name of the number of a letter does not change
along a string, at a crossing with a colour wire, at a bend, where the letter passes a local tensor on its right, or
on its left at a tensor between strings of displacement wires whose renumbering fixes it. (NR2) Across the edge of a
disc the name `x` becomes `𝐠 x`, `𝐠 = (ς⁺)⁻¹ g ς⁻`, whatever the place, and the list stored at a node is its
renumbering in names. (NR3) The lists of consecutive discs multiply and the labelled diagram vanishes unless the list
of the root is the identity; at the discs of the constructions of `D⁺`, where the labelled term of the disc does not
vanish: `𝐠_Δ = 𝐠_{Δ₁} ⋯ 𝐠_{Δₘ} 𝐠_Λ` in (C1), for every local tensor `Λ'` in its port and every filling of the discs,
the legs of `Λ` in the front being identities or reader layers; `𝐠_Δ = 𝐠_{Δ'}` in (C2), for the gate of every strip of
`D⁺` (its cup and its crossings), also when displayed as a composite; the disc of a bend has the list `1`, and
`𝐠_Δ = 𝐠_{Δ'}` in the three other forms of (C3), with the genuine cups and caps of `D⁺` and the reader layers.
(NR4) Label legs follow the tree. -/
theorem lemma_14_45_printed_full :
    -- the preamble: at a leaf `u → v` of right lift `ρ`, the wire of the position `x` is that of the number
    -- `(ς⁺)⁻¹ ς⁻ x`; the labels `z` of a tuple of `Inv₀` (a bijection, with values in the wires of their positions)
    -- form the list of exactly one renumbering, and the edge of the leaf lies in the component of that renumbering
    (∀ (ρ : Equiv.Perm 𝐕) (u v : List (Fin (plusRD X R ex).letters)),
        𝛕 (nodeTwist (𝐓𝐋𝐔).σ u v ρ) = (𝛕 (leftLift (𝐓𝐋𝐔).σ v ρ))⁻¹ * 𝛕 (leftLift (𝐓𝐋𝐔).σ u ρ) ∧
        ∀ z : 𝐆𝐒 → 𝐆𝐒,
          ((Function.Bijective z ∧ ∀ x, (z x).1 = (𝛕 (nodeTwist (𝐓𝐋𝐔).σ u v ρ) x).1) ↔
            ∃! g : (𝐑𝐃).Perms, ⇑(twSlotList 𝛕 g (nodeTwist (𝐓𝐋𝐔).σ u v ρ)) = z) ∧
          ∀ (e : Expr 𝐒 u v) (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 e), ⇑(𝐋 ρ e μ) = z →
            ∃ M, 𝐙 ρ e μ = Expr.resolve (twistedResolution 𝐑𝐃 𝐀 (nodeTwist (𝐓𝐋𝐔).σ u v ρ) (Expr.top e μ)) M) ∧
    -- (NR1)
    ((∀ (w : List (Fin (plusRD X R ex).letters)) (ς : Equiv.Perm 𝐆𝐒) (ν : 𝐆𝐒),
        name (leftLift (plusShift X R ex) w ς) ν = name ς (wordPerm (plusShift X R ex) w • ν)) ∧
      (∀ (u v : List (Fin (plusRD X R ex).letters)), (∀ a ∈ u, plusShift X R ex a = 1) →
        (∀ a ∈ v, plusShift X R ex a = 1) → ∀ (ς g : Equiv.Perm 𝐆𝐒) (ν : 𝐆𝐒),
        g • ν = ν → name (leftLift (plusShift X R ex) u ς) ν = name (leftLift (plusShift X R ex) v ς) (g • ν)) ∧
      (∀ s : Fin (plusRD X R ex).letters, plusSm X R ex s = true → ∀ (ς : Equiv.Perm 𝐆𝐒) (ν : 𝐆𝐒),
        name (leftLift (plusShift X R ex) [s] ς) ν = name ς (plusShift X R ex s • ν)) ∧
      (∀ (a : Fin (plusRD X R ex).letters) (ς : Equiv.Perm 𝐆𝐒) (ν : 𝐆𝐒),
        wordPerm (plusShift X R ex) [(plusLoopCaps X R ex).dual a, a] = 1 ∧
          name (leftLift (plusShift X R ex) [(plusLoopCaps X R ex).dual a, a] ς) ν = name ς ν) ∧
      (∀ (u v w : List (Fin (plusRD X R ex).letters)) (a : Fin (plusRD X R ex).letters) (ρ : Equiv.Perm 𝐆𝐒)
        (ν : 𝐆𝐒),
        leftLift (plusShift X R ex) (u ++ a :: w) ρ = leftLift (plusShift X R ex) u (leftLift (plusShift X R ex) (a :: w) ρ) ∧
          leftLift (plusShift X R ex) (v ++ a :: w) ρ =
            leftLift (plusShift X R ex) v (leftLift (plusShift X R ex) (a :: w) ρ) ∧
          name (leftLift (plusShift X R ex) (a :: w) ρ) ν =
            name (leftLift (plusShift X R ex) w ρ) (plusShift X R ex a • ν))) ∧
    -- (NR2)
    ((∀ (ςp g ςm : Equiv.Perm 𝐆𝐒) (x : 𝐆𝐒), name ςp (g • ςm • x) = discList ςp g ςm • x) ∧
      (∀ (w : List (Fin (plusRD X R ex).letters)) (ςp g ςm : Equiv.Perm 𝐆𝐒),
        discList (leftLift (plusShift X R ex) w ςp)
            ((wordPerm (plusShift X R ex) w)⁻¹ * g * wordPerm (plusShift X R ex) w)
            (leftLift (plusShift X R ex) w ςm) =
          discList ςp g ςm) ∧
      (∀ (g : (𝐑𝐃).Perms) (u v : List (Fin (plusRD X R ex).letters)) (ρ : Equiv.Perm 𝐕),
        twSlotList 𝛕 g (nodeTwist (𝐓𝐋𝐔).σ u v ρ) =
          discList (leftLift (plusShift X R ex) v (𝛕 ρ))
            ((𝐑𝐃).slotSigma (plusAct X R ex (leftLift (𝐓𝐋𝐔).σ v ρ) g))
            (leftLift (plusShift X R ex) u (𝛕 ρ)))) ∧
    -- (NR3)
    ((∀ (m : ℕ) (l : Fin (m + 1) → Equiv.Perm 𝐆𝐒) (g : Fin m → Equiv.Perm 𝐆𝐒),
        (List.ofFn fun j => discList (l j.castSucc) (g j) (l j.succ)).prod =
          discList (l 0) (List.ofFn g).prod (l (Fin.last m))) ∧
      (∀ ρ : Equiv.Perm 𝐆𝐒, discList ρ 1 ρ = 1) ∧
      (∀ (ρ : Equiv.Perm 𝐕) (e : Expr 𝐒 [] []) (ℓ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 e), Expr.top e ℓ ≠ 1 →
        Expr.readRoot (𝐑𝐃).comul (𝐑𝐃).root (𝐑𝐃).reading (twTerm 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 ρ e ℓ) = 0) ∧
      (∀ (ρ : Equiv.Perm 𝐕) (e : Expr 𝐒 [] []) (ℓ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 e), 𝐋 ρ e ℓ ≠ 1 →
        Expr.readRoot (𝐑𝐃).comul (𝐑𝐃).root (𝐑𝐃).reading (𝐙 ρ e ℓ) = 0) ∧
      -- (C1) `T_Δ = (T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ}) ∘ Λ′`, the legs of `Λ` in the front identities or reader layers:
      -- `𝐠_Δ = 𝐠_{Δ₁} ⋯ 𝐠_{Δₘ} 𝐠_Λ`, one list for each disc
      (∀ (ρ : Equiv.Perm 𝐕) {u w v : List (Fin (R₊).letters)} (Λ' : Expr 𝐒 u w) (μΛ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Λ') (F : C1Front 𝐒 w v) (lab : F.Local 𝐫𝐝 (𝐑𝐃).Perms) (x : F.Filling 𝐫𝐝 (𝐑𝐃).Perms) (g : (𝐑𝐃).Perms) (hr : C1FrontReads F) (hne : 𝐙 ρ (Expr.comp Λ' (F.expr x)) (g, μΛ, F.labels lab x) ≠ 0),
          𝐋 ρ (Expr.comp Λ' (F.expr x)) (g, μΛ, F.labels lab x) = (c1Lists 𝐓𝐋𝐔 𝛕 ρ F lab x).prod * 𝐋 ρ Λ' μΛ ∧ (c1Lists 𝐓𝐋𝐔 𝛕 ρ F lab x).length = F.holes) ∧
      -- (C2) the wrap by the gate of a strip of `D⁺`: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) (a : Fin (R₊).letters) (Q : List (Fin (R₊).letters)) {F' : List (Fin (R₊).letters)} (Δ' : Expr 𝐒 (next₊ a Q) F') (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 ((gate₊) a Q)) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (g₀ g₂ gX g₃ gXd : (𝐑𝐃).Perms) (hne : 𝐙 ρ (Expr.comp ((gate₊) a Q) (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a])))) (g₀, μ, (g₂, gX, (g₃, μ', gXd))) ≠ 0),
          𝐋 ρ (Expr.comp ((gate₊) a Q) (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a])))) (g₀, μ, (g₂, gX, (g₃, μ', gXd))) = 𝐋 (leftLift (𝐓𝐋𝐔).σ [dual₊ a] ρ) Δ' μ') ∧
      -- (C2) the gate displayed as a composite of two factors: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) (a : Fin (R₊).letters) (Q : List (Fin (R₊).letters)) {W F' : List (Fin (R₊).letters)} (c : Expr 𝐒 Q W) (χ : Expr 𝐒 W (List.append (α := Fin (R₊).letters) [far₊ a] (List.append (next₊ a Q) [dual₊ a]))) (hgate : (gate₊) a Q = Expr.comp c χ) (Δ' : Expr 𝐒 (next₊ a Q) F') (μc : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 c) (μχ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 χ) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (g₀ g₁ g₂ gX g₃ gXd : (𝐑𝐃).Perms) (hne : 𝐙 ρ (Expr.comp (Expr.comp c χ) (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a])))) (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd))) ≠ 0),
          𝐋 ρ (Expr.comp (Expr.comp c χ) (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a])))) (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd))) = 𝐋 (leftLift (𝐓𝐋𝐔).σ [dual₊ a] ρ) Δ' μ') ∧
      -- (C3) the disc of a bend, the nested cups of a string: its list is `1`
      (∀ (ρ : Equiv.Perm 𝐕) (U : List (Fin (R₊).letters)) (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (stringCup K₊ U)) (hne : 𝐙 ρ (stringCup K₊ U) μ ≠ 0),
          𝐋 ρ (stringCup K₊ U) μ = 1) ∧
      -- (C3) the pairing of two adjacent parts of the front: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) {P : List (Fin (R₊).letters)} (L₀ R₀ U : List (Fin (R₊).letters)) (Δ' : Expr 𝐒 P (L₀ ++ (bendWord K₊ U ++ R₀))) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (μp : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U))) (g : (𝐑𝐃).Perms) (hne : 𝐙 ρ (Expr.comp Δ' (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U))) (g, μ', μp) ≠ 0),
          𝐋 ρ (Expr.comp Δ' (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U))) (g, μ', μp) = 𝐋 ρ Δ' μ') ∧
      -- (C3) the last auxiliary wire of the port bent into the front: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) {p F' : List (Fin (R₊).letters)} (a : Fin (R₊).letters) (Δ' : Expr 𝐒 (p ++ [(K₊).dual a]) F') (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (ℓR : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (readsOn (S := 𝐒) [(K₊).dual a, a])) (g g₁ : (𝐑𝐃).Perms) (hne : 𝐙 ρ (bendFrontE K₊ a Δ') (bendFrontEL K₊ a Δ' μ' ℓR g g₁) ≠ 0),
          𝐋 ρ (bendFrontE K₊ a Δ') (bendFrontEL K₊ a Δ' μ' ℓR g g₁) = 𝐋 (leftLift (𝐓𝐋𝐔).σ [a] ρ) Δ' μ') ∧
      -- (C3) the mirror image, the bent wire before the front: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) {p F' : List (Fin (R₊).letters)} (a : Fin (R₊).letters) (Δ' : Expr 𝐒 ([a] ++ p) F') (μc : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (plusMirrorCup X R ex a p)) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (g g₁ gZ : (𝐑𝐃).Perms) (hne : 𝐙 ρ (Expr.comp (plusMirrorCup X R ex a p) (Expr.tensor (Expr.id [(K₊).dual a]) Δ')) (g, μc, (g₁, gZ, μ')) ≠ 0),
          𝐋 ρ (Expr.comp (plusMirrorCup X R ex a p) (Expr.tensor (Expr.id [(K₊).dual a]) Δ')) (g, μc, (g₁, gZ, μ')) = 𝐋 ρ Δ' μ')) ∧
    -- (NR4)
    ((∀ (l l' : Equiv.Perm 𝐕) (a : Fin (plusRD X R ex).letters) (i : Fin ((𝐑𝐃).readerCount ((𝐓𝐋𝐔).lo l a))),
        𝛕 (l'⁻¹ * l) ⟨(𝐑𝐃).letterSort ((𝐓𝐋𝐔).lo l a), (𝐑𝐃).readerSlot ((𝐓𝐋𝐔).lo l a) i⟩ =
          ⟨(𝐑𝐃).letterSort ((𝐓𝐋𝐔).lo l' a),
            (𝐑𝐃).readerSlot ((𝐓𝐋𝐔).lo l' a) (Fin.cast (((𝐡𝐫) l a).trans ((𝐡𝐫) l' a).symm) i)⟩) ∧
      ∀ (b d : Equiv.Perm 𝐕) (a : Fin (plusRD X R ex).letters) (i : Fin ((plusRD X R ex).readerCount a)),
        (𝐀 (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim [a]) (WordIdx (𝐓𝐋𝐔).dim [a]) (routeLetters X).K.K)) *
            (𝐓𝐋𝐔).liftedReader 𝐫𝐝 𝐡𝐫 b a i =
          (𝐓𝐋𝐔).liftedReader 𝐫𝐝 𝐡𝐫 d a i *
            (𝐀 (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim [a]) (WordIdx (𝐓𝐋𝐔).dim [a]) (routeLetters X).K.K)) ∧
        𝛕 (d⁻¹ * b) ⟨(𝐑𝐃).letterSort ((𝐓𝐋𝐔).lo b a),
            (𝐑𝐃).readerSlot ((𝐓𝐋𝐔).lo b a) (Fin.cast ((𝐡𝐫) b a).symm i)⟩ =
          ⟨(𝐑𝐃).letterSort ((𝐓𝐋𝐔).lo d a), (𝐑𝐃).readerSlot ((𝐓𝐋𝐔).lo d a) (Fin.cast ((𝐡𝐫) d a).symm i)⟩ ∧
        ∀ w : List (Fin (plusRD X R ex).letters), (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) w d).cinv *
            ((1 : Matrix (WordIdx (𝐓𝐋𝐔).dim w) (WordIdx (𝐓𝐋𝐔).dim w) (routeLetters X).K.K) ⊗ₖ 𝐀 (d⁻¹ * b)) *
            (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) w b).c =
          𝐀 (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim w) (WordIdx (𝐓𝐋𝐔).dim w) (routeLetters X).K.K)) := by
  obtain ⟨hP, hN1, hN2, ⟨h3a, h3b, h3c, h3d, -⟩, hN4⟩ := lemma_14_45_printed_shapes X R ex
  exact ⟨hP, hN1, hN2, ⟨h3a, h3b, h3c, h3d, plusLists_c1 X R ex, plusLists_c2 X R ex, plusLists_c2_split X R ex,
    plusLists_c3_cup X R ex, plusLists_c3_pairing X R ex, plusLists_c3_front X R ex, plusLists_c3_mirror X R ex⟩,
    hN4⟩

end SymPlGH.Paper.PrintedFirstB
