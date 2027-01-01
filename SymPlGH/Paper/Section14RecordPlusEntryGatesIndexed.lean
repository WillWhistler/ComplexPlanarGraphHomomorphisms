module

public import SymPlGH.Even.Direct.Route.RouteProbePrograms
public import SymPlGH.Paper.Section14RecordPlusEntryEvalStateTr

/-!
# The gates of the transports of the states at an indexed family of transport coupons

The gates of the transports of the states at the typed datum (`routeGate`, `routeGateE`, `routeGateEP`) read their
letter transports off the transport coupons of the route. They are stated here at any indexed family of transport
coupons (`tIdx`, as for the letter transports at the states `stateTpTI`): the gate at a typed letter and a state
(`gateI`), with its words determined by the key (`gateI_sigma_congr`), its entry (`gateIE`, `gateIE_rep`), the program
of the entries (`gateIEP`, `gateIEP_run`) and the bound of their weights (`gateIWB`, `plw_gateIE_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits plBits)

section GatesI

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (tIdx : Letter → ℕ → Fin C₀.coupons)
  (htw : ∀ x m, C₀.couponWords (tIdx x m) =
    ([canonLetter κ.names x, (canonName κ.names m, false)], [(routeTr κ x m, false), canonLetter κ.names x]))
  (htc : ∀ x m, tIdx (canonLetter κ.names x) m = tIdx x m)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ}


include htc in
/-- **The letter transport at a state** of the family depends only on the canonical letter of the untyped letter, the
current of the state and the lift of the state. -/
theorem stateTpTI_congr {y y' : Letter} {M M' : ℕ}
    (hy : canonLetter κ.names (untypeL y) = canonLetter κ.names (untypeL y'))
    (hc : stateCur cur m₀ M = stateCur cur m₀ M') (hl : stateLift V M = stateLift V M') :
    stateTpTI TD tIdx s hTC f conj (cur := cur) (m₀ := m₀) y M =
      stateTpTI TD tIdx s hTC f conj (cur := cur) (m₀ := m₀) y' M' := by
  unfold stateTpTI stateTpI
  rw [← htc (untypeL y), hy, htc, hc, hl]

variable (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

/-- **The cup of a gate** depends only on the typed letter before the state. -/
theorem heq_stateCupG {M M' : ℕ} {y y' : Letter} (ht : stateLetT κ s M y = stateLetT κ s M' y') :
    HEq (stateCupG (cur := cur) (m₀ := m₀) TD s f conj mate M y)
      (stateCupG (cur := cur) (m₀ := m₀) TD s f conj mate M' y') := by
  unfold stateCupG cupAtCur
  refine (heq_castTarget _ _).trans (HEq.trans ?_ (heq_castTarget _ _).symm)
  rw [ht]
  exact HEq.rfl

variable (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1) (hct : ∀ x m, cur m → cur (routeTr κ x m))
  (hm₀ : cur m₀) (hcanon : ∀ m, cur m → canonName κ.names m = m)


/-- **The gate of the transport of the states at a typed letter and a state** (18.9.b at the typed datum): the gate of
the bent transport of the states. -/
abbrev gateI (y : Letter) (M : ℕ) :
    SymPlGH.Evaluation.Odd.Record.Expr (TD.datum f conj).signature [stateCl TD s cur m₀ M]
      ([stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y)] ++
        ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M)] ++ [stateLoT TD s M y])) :=
  trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpTI TD tIdx s hTC f conj (cur := cur) (m₀ := m₀))
    (stateTpTI_input TD tIdx htw s hTC f conj hcs hm₀) (stateTpTI_output TD tIdx htw s hTC f conj hcs hct hm₀)
    (stateCupG TD s f conj mate) y M

include htc hcanon in
/-- **The gate with its words depends on the typed letter and the state only through their key** (the
gate data are finite). -/
theorem gateI_sigma_congr {y y' : Letter} {M M' : ℕ}
    (hk : routeLetterKey V κ.names cur m₀ y M = routeLetterKey V κ.names cur m₀ y' M') :
    (⟨_, _, gateI TD tIdx htw s hTC f conj mate hcs hct hm₀ y M⟩ :
        Σ u v, SymPlGH.Evaluation.Odd.Record.Expr (TD.datum f conj).signature u v) =
      ⟨_, _, gateI TD tIdx htw s hTC f conj mate hcs hct hm₀ y' M'⟩ := by
  simp only [routeLetterKey, routeStateKey, Prod.mk.injEq] at hk
  obtain ⟨hy, hc, hj⟩ := hk
  have hl : stateLift V M = stateLift V M' := stateLift_eq_of_liftNum hj
  have hcur : stateCur cur m₀ M = stateCur cur m₀ M' := by
    rw [← hcanon _ (cur_stateCur hm₀ M), ← hcanon _ (cur_stateCur hm₀ M'), hc]
  have htr : stateTrT κ s cur m₀ y M = stateTrT κ s cur m₀ y' M' := by
    rw [stateTrT_eq_key s m₀ cur y M, stateTrT_eq_key s m₀ cur y' M']
    simp only [routeLetterKey, routeStateKey, hy, hc, hj]
  have hyd : canonLetter κ.names (untypeL (dualLetter y)) = canonLetter κ.names (untypeL (dualLetter y')) := by
    rw [canonLetter_untypeL_dual, canonLetter_untypeL_dual, hy]
  refine trGate_sigma_eq (stateLoT_congr TD s hyd (by rw [htr])) ?_ (by rw [htr]) (stateLoT_congr TD s hy hl)
    (stateTpTI_congr TD tIdx htc s hTC f conj hy hcur hl) (heq_stateCupG TD s f conj mate (stateLetT_congr κ s hy hl))
  rw [stateCl_eq_key TD s m₀ cur M, stateCl_eq_key TD s m₀ cur M']
  simp only [routeStateKey, hc, hj]
  rfl

variable {laws : (TD.datum f conj).Laws} {Mo : MoritaLines (TD.datum f conj) laws} {hsize : ∀ b, 0 < Mo.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (ML : MultLines Mo hsize) (Pt : ProbeTables Mo hsize Λ val)
  (LB : LedgerOps Λ)

/-- **The entry of the gate at a typed letter and a state**: the entry of least weight representing its
local matrix at every consistent labelling. -/
def gateIE (y : Letter) (M : ℕ) (h : (TD.datum f conj).Perms) : Pt.LEntry :=
  lentryOfSig ML Pt LB.wt ⟨_, _, gateI TD tIdx htw s hTC f conj mate hcs hct hm₀ y M⟩ h

/-- **The entry of the gate represents its local matrix** (the hypothesis `hgateE` of the word handle at the typed
datum of the route) where some entry does at every consistent labelling. -/
theorem gateIE_rep (hcov : ∀ (y : Letter) (M : ℕ) (h : (TD.datum f conj).Perms), ∃ x : Pt.LEntry,
      ∀ ℓg : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
        (gateI TD tIdx htw s hTC f conj mate hcs hct hm₀ y M),
      (TD.datum f conj).ConsistentNode laws (gateI TD tIdx htw s hTC f conj mate hcs hct hm₀ y M) ℓg →
      Pt.LRepresents x ([stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y)] ++
        ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M)] ++ [stateLoT TD s M y]))
        (ML.lmat (gateI TD tIdx htw s hTC f conj mate hcs hct hm₀ y M) ℓg h))
    (y : Letter) (M : ℕ) (h : (TD.datum f conj).Perms)
    (ℓg : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
      (gateI TD tIdx htw s hTC f conj mate hcs hct hm₀ y M))
    (hc : (TD.datum f conj).ConsistentNode laws (gateI TD tIdx htw s hTC f conj mate hcs hct hm₀ y M) ℓg) :
    Pt.LRepresents (gateIE TD tIdx htw s hTC f conj mate hcs hct hm₀ ML Pt LB y M h)
      ([stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y)] ++
        ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M)] ++ [stateLoT TD s M y]))
      (ML.lmat (gateI TD tIdx htw s hTC f conj mate hcs hct hm₀ y M) ℓg h) :=
  lentryOfSig_rep ML Pt LB.wt _ h (hcov y M h) ℓg hc

open Classical in
/-- The gate with its words at a key: the gate at a typed letter and a state of that key. -/
def gateISigOfKey (k : Letter × ℕ × ℕ) :
    Σ u v, SymPlGH.Evaluation.Odd.Record.Expr (TD.datum f conj).signature u v :=
  if hk : ∃ p : Letter × ℕ, routeLetterKey V κ.names cur m₀ p.1 p.2 = k then
    ⟨_, _, gateI TD tIdx htw s hTC f conj mate hcs hct hm₀ hk.choose.1 hk.choose.2⟩
  else ⟨[], [], SymPlGH.Evaluation.Odd.Record.Expr.id []⟩

include htc hcanon in
/-- **The gate at the key of a typed letter and a state is their gate.** -/
theorem gateISigOfKey_key (y : Letter) (M : ℕ) :
    gateISigOfKey TD tIdx htw s hTC f conj mate hcs hct hm₀ (routeLetterKey V κ.names cur m₀ y M) =
      ⟨_, _, gateI TD tIdx htw s hTC f conj mate hcs hct hm₀ y M⟩ := by
  have hk : ∃ p : Letter × ℕ, routeLetterKey V κ.names cur m₀ p.1 p.2 = routeLetterKey V κ.names cur m₀ y M :=
    ⟨(y, M), rfl⟩
  unfold gateISigOfKey
  rw [dite_eq_left hk]
  exact gateI_sigma_congr TD tIdx htw htc s hTC f conj mate hcs hct hm₀ hcanon hk.choose_spec

/-- **The keys of the gates**: the keys of the typed letters and the states with the labels. -/
def gateIKeys : List ((Letter × ℕ × ℕ) × (TD.datum f conj).Perms) :=
  (routeLetterKeys V κ.names).flatMap fun k =>
    (Finset.univ : Finset (TD.datum f conj).Perms).toList.map fun h => (k, h)

theorem mem_gateIKeys (y : Letter) (M : ℕ) (h : (TD.datum f conj).Perms) :
    (routeLetterKey V κ.names cur m₀ y M, h) ∈ gateIKeys TD f conj :=
  List.mem_flatMap.mpr ⟨_, routeLetterKey_mem κ.names cur m₀ y M,
    List.mem_map.mpr ⟨h, Finset.mem_toList.mpr (Finset.mem_univ h), rfl⟩⟩

/-- The entry of the gate at a key and a label. -/
def gateIVal (p : (Letter × ℕ × ℕ) × (TD.datum f conj).Perms) : Pt.LEntry :=
  lentryOfSig ML Pt LB.wt (gateISigOfKey TD tIdx htw s hTC f conj mate hcs hct hm₀ p.1) p.2

include htc hcanon in
theorem gateIVal_key (y : Letter) (M : ℕ) (h : (TD.datum f conj).Perms) :
    gateIVal TD tIdx htw s hTC f conj mate hcs hct hm₀ ML Pt LB (routeLetterKey V κ.names cur m₀ y M, h) =
      gateIE TD tIdx htw s hTC f conj mate hcs hct hm₀ ML Pt LB y M h := by
  simp only [gateIVal, gateISigOfKey_key TD tIdx htw htc s hTC f conj mate hcs hct hm₀ hcanon, gateIE]

/-- **The entries of the gates as a program**: the table of the entries at the keys and the labels, at the key of the
typed letter and the state. -/
def gateIEP (curProgram : Program ℕ Bool NB BB) : Program (Letter × ℕ × (TD.datum f conj).Perms) Pt.LEntry
    (prodBitEncoding letterBits (prodBitEncoding NB permsBits)) (plBits Pt LB) :=
  let I := prodBitEncoding letterBits (prodBitEncoding NB (permsBits (R := TD.datum f conj)))
  let y : Program _ Letter I letterBits := projectFirst _ _
  let M : Program _ ℕ I NB := (projectFirst _ _).comp (projectSecond _ _)
  let h : Program _ (TD.datum f conj).Perms I permsBits := (projectSecond _ _).comp (projectSecond _ _)
  (fixedFiniteValueTableProgram (prodBitEncoding (prodBitEncoding letterBits (prodBitEncoding NB NB)) permsBits)
      (plBits Pt LB) (gateIKeys TD f conj) (gateIVal TD tIdx htw s hTC f conj mate hcs hct hm₀ ML Pt LB) none).comp
    (((routeLetterKeyProgram V κ.names m₀ curProgram).comp (y.fanout M)).fanout h)

include htc hcanon in
/-- **The program gives the entry of the gate at every typed letter, state and label** (the hypothesis `hgate` of the
walk). -/
theorem gateIEP_run {curProgram : Program ℕ Bool NB BB} (hcur : ∀ n, curProgram.run n = true ↔ cur n) (y : Letter) (M : ℕ)
    (h : (TD.datum f conj).Perms) :
    (gateIEP TD tIdx htw s hTC f conj mate hcs hct hm₀ ML Pt LB curProgram).run (y, M, h) =
      gateIE TD tIdx htw s hTC f conj mate hcs hct hm₀ ML Pt LB y M h := by
  simp only [gateIEP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    routeLetterKeyProgram_run hcur]
  rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_gateIKeys TD f conj y M h),
    gateIVal_key TD tIdx htw htc s hTC f conj mate hcs hct hm₀ hcanon]

/-- The bound of the weights of the entries of the gates: the sum of the weights of the table. -/
def gateIWB : ℕ :=
  ((gateIKeys TD f conj).map fun p => Pt.plw LB.wt (gateIVal TD tIdx htw s hTC f conj mate hcs hct hm₀ ML Pt LB p)).sum

include htc hcanon in
/-- **The entries of the gates weigh at most `gateIWB`** (the hypothesis `hGw` of the walk). -/
theorem plw_gateIE_le (y : Letter) (M : ℕ) (h : (TD.datum f conj).Perms) :
    Pt.plw LB.wt (gateIE TD tIdx htw s hTC f conj mate hcs hct hm₀ ML Pt LB y M h) ≤
      gateIWB TD tIdx htw s hTC f conj mate hcs hct hm₀ ML Pt LB := by
  rw [← gateIVal_key TD tIdx htw htc s hTC f conj mate hcs hct hm₀ hcanon]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, mem_gateIKeys TD f conj y M h, rfl⟩)

end GatesI

end SymPlGH.Paper.Section14Record
