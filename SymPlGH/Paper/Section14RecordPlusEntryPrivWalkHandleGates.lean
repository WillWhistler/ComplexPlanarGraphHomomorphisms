module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkHandle
public import SymPlGH.Paper.Section14RecordPlusEntryProbeStrips

/-!
# The gates of the word handle of the walk of an entry of `D⁺` (Lemma 14.37)

The gates of the transports of the states of `D⁺` depend with their words on the typed letter and the state only
through their key (`gateI_sigma_congr`). Listed over the finitely many keys they form a family `plusGateFam` of local
maps of the typed datum of `D⁺` (`plusGate_mem_fam`). When the probe tables hold the local matrices of its members at
every labelling (as they do for the members of the family `Gx` of the tables of the entries, `plusTabsAt_spec`), one
entry represents the local matrix of the gate at every consistent labelling at every typed letter of an old letter
(`plusGate_cover`): there the letter transport is natural, so the gate is forced and has one consistent labelling.
The word handle of the walk then represents the typed images of the word nodes the walk reaches
(`plusTypedHandleRepOn_gateFam`, `plusTypedHandleRepOn` with the gates read off the family).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps)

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

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐑𝐓" => plusTDatum X R ex
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
local notation "𝐍" => (routeKeyData X R).names
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐡𝐝₀" => (plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐡𝐝'" => (plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X R).names (routePerm X)
local notation "𝐂𝐥" => stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X)
local notation "𝐓𝐫" => stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)
local notation "𝐆" => trGate (stateLoT (plusTD X R ex) 𝐬) (stateCl (plusTD X R ex) 𝐬 (plusCurS X R) (routeM₀ X))
  (stateTrT (routeKeyData X R) 𝐬 (plusCurS X R) (routeM₀ X)) (plusStateTpS X R ex) (plusStateTpS_input X R ex)
  (plusStateTpS_output X R ex) (stateCupG (cur := plusCurS X R) (m₀ := routeM₀ X) (plusTD X R ex) 𝐬 𝐟 𝐜
    (tablePerm_dual D DL DR C X.fixed X.finite))

variable {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ}
  {Tb : EvenTables (plusML X R ex) (plusML_size_pos X R ex) Λ val}
  {Pt : ProbeTables (plusML X R ex) (plusML_size_pos X R ex) Λ val} {Rd : ReadTables Pt Tb} (LB : LedgerOps Λ)

/-- **The gates of the transports of the states of `D⁺` with their words, listed over the keys** of the typed letters
and the states. -/
def plusGateFam (i : Fin (routeLetterKeys (ClassVariant D DL DR C) 𝐍).length) :
    Σ u v, OExpr (𝐑𝐓).signature u v :=
  gateISigOfKey (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) 𝐬 (plusTypedCouponsOf X R ex) 𝐟 𝐜
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusCurS_perm X R) (plusCurS_tr X R) (plusCurS_m₀ X R)
    ((routeLetterKeys (ClassVariant D DL DR C) 𝐍).get i)

/-- **The gate of the transport at a typed letter and a state is a member of the family.** -/
theorem plusGate_mem_fam (y : Letter) (M : ℕ) :
    ∃ i, plusGateFam X R ex i = ⟨_, _, 𝐆 y M⟩ := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp
    (routeLetterKey_mem (V := ClassVariant D DL DR C) 𝐍 (plusCurS X R) (routeM₀ X) y M)
  refine ⟨i, ?_⟩
  rw [plusGateFam, hi]
  exact gateISigOfKey_key (plusTD X R ex) (plusTIdxS X R ex) (plusTIdxS_words X R ex) (plusTIdxS_canon X R ex) 𝐬
    (plusTypedCouponsOf X R ex) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite) (plusCurS_perm X R)
    (plusCurS_tr X R) (plusCurS_m₀ X R) (plusCurS_canon X R) y M

attribute [local irreducible] plusCore plusTD in
/-- **One entry of the probe tables represents the local matrix of the gate of a transport at every consistent
labelling** (Lemma 14.37), at every typed letter of an old letter, when the local representatives contain
the local matrices of the members of the family of the gates at every labelling: the letter transport is natural, so
the gate is forced (`forced_trGate`) and has one consistent labelling (`forced_unique`). -/
theorem plusGate_cover
    (hcovG : ∀ E, (∃ i, plusGateFam X R ex i = E) →
      ∀ (ℓ : Expr.Labels (𝐑𝐓).Perms (𝐑𝐓).readerCount E.2.2) (h : (𝐑𝐓).Perms),
        ∃ a, Pt.lrep a = (plusMLs X R ex).lmat E.2.2 ℓ h ∧ Pt.lout a = E.2.1) :
    ∀ y : Letter, (∃ x : Letter, x.1 ∈ (routeTable X R).oldLetters ∧ untypeL y = canonLetter 𝐍 x) →
      ∀ (M : ℕ) (h : (𝐑𝐓).Perms), ∃ x : Pt.LEntry,
        ∀ ℓg : Expr.Labels (𝐑𝐓).Perms (𝐑𝐓).readerCount (𝐆 y M),
        (𝐑𝐓).ConsistentNode (plusTD_laws X R ex) (𝐆 y M) ℓg →
        Pt.LRepresents x ([stateLoT (plusTD X R ex) 𝐬 (𝐓𝐫 y M) (dualLetter y)] ++ ([𝐂𝐥 (𝐓𝐫 y M)] ++
          [stateLoT (plusTD X R ex) 𝐬 M y])) ((plusMLs X R ex).lmat (𝐆 y M) ℓg h) := by
  intro y hy M h
  have mate := tablePerm_dual D DL DR C X.fixed X.finite
  have hFcup := forced_letterCupOf (R := 𝐑𝐓) (plusTD_laws X R ex) (plusTD X R ex).lo 𝐡𝐝'
  have hF : Forced (𝐑𝐓) (plusTD_laws X R ex) (𝐆 y M) :=
    forced_trGate (forced_cupAtCur (stateLoT_eq (plusTD X R ex) 𝐬) (stateLoT_far (plusTD X R ex) 𝐬 mate) hFcup)
      (plusStateTpS_natural X R ex y hy M)
  obtain ⟨ℓ₀, hc₀⟩ := exists_consistent_forced (laws := plusTD_laws X R ex) _ hF
  obtain ⟨a, ha, hla⟩ := hcovG _ (plusGate_mem_fam X R ex y M) ℓ₀ h
  refine ⟨some (some (1, a)), fun ℓg hcg => Or.inr ⟨1, a, rfl, hla, ?_⟩⟩
  rw [map_one, Units.val_one, one_smul, ha, forced_unique (laws := plusTD_laws X R ex) _ hF ℓ₀ ℓg hc₀ hcg]

attribute [local irreducible] plusCore plusTD in
set_option maxHeartbeats 1600000 in
/-- **The word handle of the walk at the typed datum of `D⁺` represents the typed images of the word nodes the walk
reaches** (Lemma 14.37; the field `hHO`), read on the inputs moved by
the labels at the left lifts of their input words (`mv`), at a condition `CC` of the frames of the walk under which
the oracle value of a word node other than a cap has its typed letters and shape (`hQ`), a table entry is a transport
(`hL`), a cap is off the rails (`hnr`) with the shape of its oracle value (`hcap`) and the moved input is the oracle
word of a read cap or transport (`hin`); at a table `tbl` with the transports of `D⁺`, the tables of the entries
holding the bank and leaf rows (`hbank`, `hleaf`) with their coupon selections, the caps carrying and the cups of lines
not, the probe tables representing the gates and the identities with the read rows and the strip banks, and the
reading reading dual letters at the slots of the letters. -/
theorem plusTypedHandleRepOn_gateFam
    {tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))}
    (htr : ∀ u v, tbl (plusTrLabel X R) u v = plusTableT X R ex (plusTrLabel X R) u v)
    (ws : WordProgram) (PT : DecoProgram) (DT : DecoReading (𝐑𝐓))
    {carries : Fin (𝐑𝐓).signature.coupons → Bool}
    {leaf : ∀ {u v : List (Fin (𝐑𝐓).letters)} (e : OExpr (𝐑𝐓).signature u v),
      Expr.Labels (𝐑𝐓).Perms (𝐑𝐓).readerCount e → (𝐑𝐓).Perms → SelWord (𝐑𝐓) → Fin (plusML X R ex).blocks → Tb.Entry}
    {d : ℕ} (code : (𝐑𝐓).Perms ↪ Fin d) (hr : ∀ a, (𝐑𝐓).readerCount a ≤ d)
    (couponSel : CouponSelL (plusTD_laws X R ex) (plusCouponOutS X R ex) carries (plusML X R ex).isLine)
    (hcarry : ∀ b, carries (datumCap (𝐑𝐓) b) = true)
    (hcarryC : ∀ b, (plusML X R ex).isLine b → carries (datumCup (𝐑𝐓) b) = false)
    (hbank : ∀ {u v : List (Fin (𝐑𝐓).letters)} (e : OExpr (𝐑𝐓).signature u v)
      (ℓ : Expr.Labels (𝐑𝐓).Perms (𝐑𝐓).readerCount e) (h : (𝐑𝐓).Perms)
      (su sv : SelWord (𝐑𝐓)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin (plusML X R ex).blocks),
      (𝐑𝐓).ConsistentNode (plusTD_laws X R ex) e ℓ → KeepsSel (plusTD_laws X R ex) (plusCouponOutS X R ex) e →
      LineExpr (plusML X R ex) e → sv = outSel (plusCouponOutS X R ex) e ℓ (SelWord.move h su) →
      InLines Tb.rep ((plusWL X R ex).fullRowOf (plusML_size_pos X R ex) e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin (𝐑𝐓).letters)} (e : OExpr (𝐑𝐓).signature u v)
      (ℓ : Expr.Labels (𝐑𝐓).Perms (𝐑𝐓).readerCount e) (h : (𝐑𝐓).Perms)
      (su sv : SelWord (𝐑𝐓)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin (plusML X R ex).blocks),
      e.IsLeaf carries → (𝐑𝐓).ConsistentNode (plusTD_laws X R ex) e ℓ → LineExpr (plusML X R ex) e →
      sv = outSel (plusCouponOutS X R ex) e ℓ (SelWord.move h su) →
      Tb.Represents (leaf e ℓ h su c) ((plusWL X R ex).fullRowOf (plusML_size_pos X R ex) e ℓ h su sv eu ev c))
    (hcovG : ∀ E, (∃ i, plusGateFam X R ex i = E) →
      ∀ (ℓ : Expr.Labels (𝐑𝐓).Perms (𝐑𝐓).readerCount E.2.2) (h : (𝐑𝐓).Perms),
        ∃ a, Pt.lrep a = (plusMLs X R ex).lmat E.2.2 ℓ h ∧ Pt.lout a = E.2.1)
    (hcovI : ∀ (x : Σ a : Fin (𝐑𝐓).letters, Fin ((𝐑𝐓).readerCount a)) (t : (𝐑𝐓).Perms)
      (c : Fin (plusML X R ex).blocks),
      ∃ e : Pt.Entry,
        Pt.Represents e ((plusMLs X R ex).prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hreadT : ∀ (x : Σ a : Fin (𝐑𝐓).letters, Fin ((𝐑𝐓).readerCount a)) (c' : Fin (plusML X R ex).blocks)
      (r : Fin Pt.n), InLines Tb.rep ((plusML X R ex).readRow (plusML_size_pos X R ex) [x] rfl c' (Pt.rep r)))
    (hSB : ∀ (Y : Word) (N : ℕ), PortNest.StripBank (fun y M => stateLoT (plusTD X R ex) 𝐬 (𝐓𝐫 y M) (dualLetter y))
      (fun y M => stateLoT (plusTD X R ex) 𝐬 M y) 𝐓𝐫 (portW := fun M => [𝐂𝐥 M]) 𝐆 (plusMLs X R ex) Pt Y.reverse N
      (SymPlGH.Evaluation.Odd.Record.Expr.id [𝐂𝐥 (innerPort 𝐓𝐫 Y.reverse N)]) 1)
    (hD : DualStarts DT) (hDlo : ∀ x, DT.lo x = (plusTD X R ex).lo x)
    (Or Ir : ℕ → DecoSel (𝐑𝐓) (𝐑𝐓).Perms) {Sel : Type}
    (CC : CExpr (plusRD X R ex).signature → List (Fin d) → ℕ → 𝐇 → (𝐑𝐓).Perms → 𝐇 → Sel → Prop)
    (mv : (𝐑𝐓).Perms → 𝐇 → Sel → DecoSel (𝐑𝐓) (𝐑𝐓).Perms) (inProgram : CExpr (plusRD X R ex).signature → 𝐇)
    (hQ : ∀ c y off ρ h t σ, IsWordNode c → CC c y off ρ h t σ → (∀ q, c ≠ .cap q) →
      TurnLettersT 𝐓𝐋𝐔 (plusLo X R ex) 𝐭𝐥 ws (plusTD X R ex).lo PT DT c ρ (Or off) ∧
        OracleShapeT 𝐓𝐋𝐔 (plusLo X R ex) 𝐭𝐥 ws PT (plusTrLabel X R) (fun _ => false) Ir c ρ off (Or off))
    (hL : ∀ c y off ρ h t σ, IsWordNode c → CC c y off ρ h t σ → TDLeafOK (plusTrLabel X R) c)
    (rail : Letter → Bool)
    (hnr : ∀ q y off ρ h t σ, CC (.cap q) y off ρ h t σ → ∀ a ∈ portWordAt ws q, rail a = false)
    (hcap : ∀ q y off ρ h t σ, CC (.cap q) y off ρ h t σ → railWord rail (portWordAt ws q) = false →
      OracleShapeT 𝐓𝐋𝐔 (plusLo X R ex) 𝐭𝐥 ws PT (plusTrLabel X R) (fun _ => false) Ir (.cap q) ρ off (Or off))
    (hin : ∀ c y off ρ h t σ, IsWordNode c → CC c y off ρ h t σ →
      InputCT PT DT (plusTrLabel X R) Or Ir c off 1 (mv h (permLift (inProgram c) ρ) σ)) :
    TypedHandleRepOn (plusTD_laws X R ex) 𝐓𝐋𝐔 (plusTypedImage X R ex) (plusLo X R ex) 𝐡𝐝₀ tbl ws PT DT Tb
      (plusCouponOutS X R ex) hr code (plusWL X R ex) Or
      (fun c ρ off => IsWordNode c ∧ ∃ y h t σ, CC c y off ρ h t σ)
      (fun c ρ off g τ => IsWordNode c ∧ ∃ y h t σ, CC c y off ρ h t σ ∧ g = 1 ∧ τ = mv h (permLift (inProgram c) ρ) σ)
      (memoHOS (plusTD_laws X R ex) 𝐓𝐋𝐔 (plusTypedImage X R ex) (plusLo X R ex) tbl ws (plusTD X R ex).lo 𝐡𝐝'
        (plusTD_capsForced X R ex) PT DT Tb (plusCouponOutS X R ex) carries leaf
        (letterCupH (plusTD X R ex).lo (decoAlg PT DT) Tb leaf) (plusClStrand X R ex) (plusTrStrand X R)
        (plusTrLabel X R) hr Pt Rd (plusGateES X R ex Pt LB) (idProbeH (plusMLs X R ex) Pt LB.wt) Or Ir) := by
  have hf := plusTD_rangeSection X R ex
  have mate := tablePerm_dual D DL DR C X.fixed X.finite
  have hFcup := forced_letterCupOf (R := 𝐑𝐓) (plusTD_laws X R ex) (plusTD X R ex).lo 𝐡𝐝'
  have cups := mapRep_letterCupOf (R := 𝐑𝐓) (plusTD X R ex).lo 𝐡𝐝' ((plusTD X R ex).cupsGenuine hf)
  have caps := mapRep_letterCapOf (R := 𝐑𝐓) (plusTD X R ex).lo 𝐡𝐝' ((plusTD X R ex).capsGenuine hf)
  have hdL : ∀ b, (plusML X R ex).isLine b → (plusML X R ex).isLine ((𝐑𝐓).dual b) := plusML_isLine_dual X R ex
  refine typedHandleRepOn_walk CC mv inProgram ?_ hDlo hQ hL rail hnr hcap hin
  exact memoHOS_rep_out_on (cupG := stateCupG (cur := plusCurS X R) (m₀ := routeM₀ X) (plusTD X R ex) 𝐬 𝐟 𝐜 mate)
    (capG := stateCapG (cur := plusCurS X R) (m₀ := routeM₀ X) (plusTD X R ex) 𝐬 𝐟 𝐜 mate) code hr (plusWL X R ex)
    (plusMLs X R ex) (lo_routeTypedLetter (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex))
    (routeLifted_σ_lo_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) mate)
    (routeTypedLetter_dual (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex) mate) (plusHcupT X R ex)
    (fun ρ a => routeTypedCoupon_cap_lo (plusTypedCouponsOf X R ex) mate ρ a)
    (plusCouponOutS_letters X R ex) couponSel hFcup cups
    (selNodes_letterCapOf (R := 𝐑𝐓) (plusTD X R ex).lo 𝐡𝐝' hcarry) caps hbank hleaf
    (letterCupH_rep_out (plusWL X R ex) (plusCouponOutS_letters X R ex) hcarryC ((plusTD X R ex).cupsGenuine hf) hleaf)
    (fun l => decide (l ≠ plusTrLabel X R))
    (fun l hl hs => absurd hs (by simp [hl])) (fun l hl hs => absurd hs (by simp [hl]))
    (plusStateTpS_natural X R ex) (plusTransportKeepsS X R ex)
    (forced_cupAtCur (stateLoT_eq (plusTD X R ex) 𝐬) (stateLoT_far (plusTD X R ex) 𝐬 mate) hFcup)
    (forced_capAtCur (stateLoT_eq (plusTD X R ex) 𝐬) (stateLoT_far (plusTD X R ex) 𝐬 mate) (plusTD_capsForced X R ex))
    (mapRep_cupAtCur (stateLoT_eq (plusTD X R ex) 𝐬) (stateLoT_far (plusTD X R ex) 𝐬 mate) cups)
    (mapRep_capAtCur (stateLoT_eq (plusTD X R ex) 𝐬) (stateLoT_far (plusTD X R ex) 𝐬 mate) caps)
    (pieceCapT_capAtCur (stateLoT_eq (plusTD X R ex) 𝐬) (stateLoT_far (plusTD X R ex) 𝐬 mate)
      (plusTD_capsForced X R ex) caps ((plusTD X R ex).readCapT_letter_route hf (routeLetters X).conj_emb
        (plusTD_laws X R ex)))
    (fun y N => by
      rw [stateLoT_far (plusTD X R ex) 𝐬 mate, stateLoT_eq (plusTD X R ex) 𝐬, (plusTD X R ex).datum_letterDim,
        (plusTD X R ex).datum_letterDim, (plusTD X R ex).lo_dual, (plusTD X R ex).dim_dual])
    (fun p hp => (lineExpr_castTarget _ _).mpr
      ((lineExpr_letterCupOf_of_dual (M := plusML X R ex) (plusTD X R ex).lo 𝐡𝐝' hdL _ hp).2))
    (fun a ha => (lineExpr_letterCapOf_of_dual (M := plusML X R ex) (plusTD X R ex).lo 𝐡𝐝' hdL a ha).2)
    (fun y hy M h ℓg hc => lentryOfSig_rep (plusMLs X R ex) Pt LB.wt _ h (plusGate_cover X R ex hcovG y hy M h) ℓg hc)
    (idProbeH_rep_of_represents hcovI) hreadT hSB (selOf_dual_val hD) hDlo
    (fun s t e he ρ hU i fb hpw => plusTransportNodeTS X R ex (plusTypedImage X R ex) (plusTypedImage_coupon X R ex) ws
      PT s t e ((htr _ _).symm.trans he) ρ hU i fb hpw) Or Ir

end SymPlGH.Paper.Section14Record
