module

public import SymPlGH.Even.Direct.Route.RouteStatePrograms
public import SymPlGH.Even.Direct.Route.RouteProbeProgTD

/-!
# The gates of the transports of the states at the typed datum as a program

Lemma 14.37 (the gate `T` of a bent transport at one letter, and the transition tables), at the typed datum of the
route (Section 13 and Lemma 14.37: the gate data are finite).

The gate of the transport of the states at a typed letter `y` and a state `M` (`routeGate`, the gate `trGate` of the
states) is built from its data: the cup of the dual letter beside the current, the current, the transported current,
the letter before the state and the letter transport (`trGateOfData`, `trGate_eq_ofData`); expressions with their
words built from equal data are equal (`trGateOfData_sigma`, `trGate_sigma_eq`). At the typed datum these data are read
off the key of the letter and the state (`routeLetterKey`: the canonical letter of the untyped letter, the canonical
name of the current of the state and the number of its lift), so the gate with its words depends on `(y, M)` only
through the key (`routeGate_sigma_congr`).

The entry of the gate (`routeGateE`) is the entry of least weight representing its local matrix at every consistent
labelling (`lentryOfSig`); it represents the gate where some entry does (`routeGateE_rep`). Through the key it is read
off a fixed table at the keys and the labels (`routeGateEP`, `routeGateEP_run`: the program computes the entry on
every letter, state and label), and its weight is bounded by the weights of the table (`plw_routeGateE_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

/-! ## The gate from its data -/

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (Letter dualLetter OExpr)

section GateData

variable {n : ℕ} {S : CouponSignature n}

/-- **A gate from its data** (Section 14): the cup `cup` of the dual letter beside the current `b`, then the letter
transport `k` of the current through the letter, from `[b]` to `[a, c, d]`. -/
def trGateOfData (a b c d : Fin n) (k : Fin S.coupons) (hin : S.input k = [d, b]) (hout : S.output k = [c, d])
    (cup : OExpr S [] [a, d]) : Expr S [b] ([a] ++ ([c] ++ [d])) :=
  Expr.comp (u := [] ++ [b]) (v := [a, d] ++ [b]) (w := [a] ++ [c, d]) (Expr.tensor cup (Expr.id [b]))
    (Expr.tensor (u := [a]) (v := [a]) (u' := [d, b]) (v' := [c, d]) (Expr.id [a]) (hout ▸ hin ▸ Expr.coupon k))

/-- **Gates built from equal data are equal with their words.** -/
theorem trGateOfData_sigma {a b c d a' b' c' d' : Fin n} {k k' : Fin S.coupons} {hin : S.input k = [d, b]}
    {hout : S.output k = [c, d]} {hin' : S.input k' = [d', b']} {hout' : S.output k' = [c', d']}
    {cup : OExpr S [] [a, d]} {cup' : OExpr S [] [a', d']} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (hk : k = k') (hcup : HEq cup cup') :
    (⟨_, _, trGateOfData a b c d k hin hout cup⟩ : Σ u v, Expr S u v) =
      ⟨_, _, trGateOfData a' b' c' d' k' hin' hout' cup'⟩ := by
  subst ha hb hc hd hk
  cases hcup
  rfl

end GateData

section Gate

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters)
  (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y])

variable {lo cl tr tp tin tout cupG}

/-- **Two gates with equal data are equal with their words**: equal dual letters beside the transported currents, equal
currents, equal letters before the states, equal letter transports and equal cups. -/
theorem trGate_sigma_eq {y y' : Letter} {N N' : ℕ} (h1 : lo (tr y N) (dualLetter y) = lo (tr y' N') (dualLetter y'))
    (h2 : cl N = cl N') (h3 : cl (tr y N) = cl (tr y' N')) (h4 : lo N y = lo N' y') (h5 : tp y N = tp y' N')
    (h6 : HEq (cupG N y) (cupG N' y')) :
    (⟨_, _, trGate lo cl tr tp tin tout cupG y N⟩ : Σ u v, Expr R.signature u v) =
      ⟨_, _, trGate lo cl tr tp tin tout cupG y' N'⟩ :=
  trGateOfData_sigma h1 h2 h3 h4 h5 h6

end Gate

/-! ## The entry of a node with its words -/

section Entry

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (ML : MultLines M hsize)
  (Pt : ProbeTables M hsize Λ val) (wt : Λ → ℕ)

/-- **The entry of a node with its words** (Lemma 14.37): the entry of least weight representing its local matrix into
its output word at every consistent labelling. -/
def lentryOfSig (E : Σ u v, Expr R.signature u v) (h : R.Perms) : Pt.LEntry :=
  choiceEntryW (Pt.plw wt) fun x => ∀ ℓg : Expr.Labels R.Perms R.readerCount E.2.2, R.ConsistentNode laws E.2.2 ℓg →
    Pt.LRepresents x E.2.1 (ML.lmat E.2.2 ℓg h)

/-- **The entry of a node represents its local matrix** where some entry does at every consistent labelling. -/
theorem lentryOfSig_rep {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : R.Perms)
    (hcov : ∃ x : Pt.LEntry, ∀ ℓg : Expr.Labels R.Perms R.readerCount e, R.ConsistentNode laws e ℓg →
      Pt.LRepresents x v (ML.lmat e ℓg h)) :
    ∀ ℓg : Expr.Labels R.Perms R.readerCount e, R.ConsistentNode laws e ℓg →
      Pt.LRepresents (lentryOfSig ML Pt wt ⟨u, v, e⟩ h) v (ML.lmat e ℓg h) :=
  choiceEntryW_spec hcov

end Entry

end SymPlGH.Evaluation.Odd.Record

/-! ## The gates of the route -/

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits plBits)

/-! ### The data of the gates read at the key -/

section StateData

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)) (s : Letter → Equiv.Perm V)

/-- States with equal numbers of their lifts have equal lifts. -/
theorem stateLift_eq_of_liftNum {N N' : ℕ} (h : liftNum V (Nat.unpair N).2 = liftNum V (Nat.unpair N').2) :
    stateLift V N = stateLift V N' := by
  unfold stateLift
  rw [← typedLift_liftNum V, h, typedLift_liftNum]

/-- The canonical letter of the untyped letter of a dual letter is the dual of the canonical letter. -/
theorem canonLetter_untypeL_dual (names : List ℕ) (y : Letter) :
    canonLetter names (untypeL (dualLetter y)) = dualLetter (canonLetter names (untypeL y)) :=
  rfl

/-- **The letter before a state** depends only on the canonical letter of the untyped letter and the lift of the
state. -/
theorem stateLoT_congr {N N' : ℕ} {z z' : Letter}
    (hz : canonLetter κ.names (untypeL z) = canonLetter κ.names (untypeL z')) (hN : stateLift V N = stateLift V N') :
    stateLoT TD s N z = stateLoT TD s N' z' := by
  simp only [stateLoT, stateLo, hz, hN]

variable (κ) in
/-- **The typed letter before a state** depends only on the canonical letter of the untyped letter and the lift of
the state. -/
theorem stateLetT_congr {N N' : ℕ} {z z' : Letter}
    (hz : canonLetter κ.names (untypeL z) = canonLetter κ.names (untypeL z')) (hN : stateLift V N = stateLift V N') :
    stateLetT κ s N z = stateLetT κ s N' z' := by
  simp only [stateLetT, hz, hN]

end StateData

section Gates

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ}

/-- **The letter transport at a state** depends only on the canonical letter of the untyped letter, the canonical
name of the current of the state and the lift of the state. -/
theorem stateTpT_congr {y y' : Letter} {M M' : ℕ}
    (hy : canonLetter κ.names (untypeL y) = canonLetter κ.names (untypeL y'))
    (hc : canonName κ.names (stateCur cur m₀ M) = canonName κ.names (stateCur cur m₀ M'))
    (hl : stateLift V M = stateLift V M') :
    stateTpT TD H s hTC f conj cur m₀ y M = stateTpT TD H s hTC f conj cur m₀ y' M' := by
  simp only [stateTpT, stateTp, RouteCoupons.transIdx, hy, hc, hl]

variable (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

omit [StarRing L.K] in
/-- **The cup of a gate** depends only on the typed letter before the state. -/
theorem heq_stateCupG {M M' : ℕ} {y y' : Letter} (ht : stateLetT κ s M y = stateLetT κ s M' y') :
    HEq (stateCupG (cur := cur) (m₀ := m₀) TD s f conj mate M y)
      (stateCupG (cur := cur) (m₀ := m₀) TD s f conj mate M' y') := by
  unfold stateCupG cupAtCur
  refine (heq_castTarget _ _).trans (HEq.trans ?_ (heq_castTarget _ _).symm)
  rw [ht]
  exact HEq.rfl

variable (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1) (hct : ∀ x m, cur m → cur (routeTr κ x m))
  (hm₀ : cur m₀)

/-- **The gate of the transport of the states at a typed letter and a state** (Section 14 at the
typed datum): the gate of
the bent transport of the states. -/
abbrev routeGate (y : Letter) (M : ℕ) :
    SymPlGH.Evaluation.Odd.Record.Expr (TD.datum f conj).signature [stateCl TD s cur m₀ M]
      ([stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y)] ++
        ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M)] ++ [stateLoT TD s M y])) :=
  trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
    (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
    (stateCupG TD s f conj mate) y M

/-- **The gate with its words depends on the typed letter and the state only through their key** (Lemma 14.37: the
gate data are finite). -/
theorem routeGate_sigma_congr {y y' : Letter} {M M' : ℕ}
    (hk : routeLetterKey V κ.names cur m₀ y M = routeLetterKey V κ.names cur m₀ y' M') :
    (⟨_, _, routeGate TD H s hTC f conj mate hcs hct hm₀ y M⟩ :
        Σ u v, SymPlGH.Evaluation.Odd.Record.Expr (TD.datum f conj).signature u v) =
      ⟨_, _, routeGate TD H s hTC f conj mate hcs hct hm₀ y' M'⟩ := by
  simp only [routeLetterKey, routeStateKey, Prod.mk.injEq] at hk
  obtain ⟨hy, hc, hj⟩ := hk
  have hl : stateLift V M = stateLift V M' := stateLift_eq_of_liftNum hj
  have htr : stateTrT κ s cur m₀ y M = stateTrT κ s cur m₀ y' M' := by
    rw [stateTrT_eq_key s m₀ cur y M, stateTrT_eq_key s m₀ cur y' M']
    simp only [routeLetterKey, routeStateKey, hy, hc, hj]
  have hyd : canonLetter κ.names (untypeL (dualLetter y)) = canonLetter κ.names (untypeL (dualLetter y')) := by
    rw [canonLetter_untypeL_dual, canonLetter_untypeL_dual, hy]
  refine trGate_sigma_eq (stateLoT_congr TD s hyd (by rw [htr])) ?_ (by rw [htr]) (stateLoT_congr TD s hy hl)
    (stateTpT_congr TD H s hTC f conj hy hc hl) (heq_stateCupG TD s f conj mate (stateLetT_congr κ s hy hl))
  rw [stateCl_eq_key TD s m₀ cur M, stateCl_eq_key TD s m₀ cur M']
  simp only [routeStateKey, hc, hj]
  rfl

variable {laws : (TD.datum f conj).Laws} {Mo : MoritaLines (TD.datum f conj) laws} {hsize : ∀ b, 0 < Mo.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (ML : MultLines Mo hsize) (Pt : ProbeTables Mo hsize Λ val)
  (LB : LedgerOps Λ)

/-- **The entry of the gate at a typed letter and a state** (Lemma 14.37): the entry of least weight representing its
local matrix at every consistent labelling. -/
def routeGateE (y : Letter) (M : ℕ) (h : (TD.datum f conj).Perms) : Pt.LEntry :=
  lentryOfSig ML Pt LB.wt ⟨_, _, routeGate TD H s hTC f conj mate hcs hct hm₀ y M⟩ h

open Classical in
/-- The gate with its words at a key: the gate at a typed letter and a state of that key. -/
def routeGateSigOfKey (k : Letter × ℕ × ℕ) :
    Σ u v, SymPlGH.Evaluation.Odd.Record.Expr (TD.datum f conj).signature u v :=
  if hk : ∃ p : Letter × ℕ, routeLetterKey V κ.names cur m₀ p.1 p.2 = k then
    ⟨_, _, routeGate TD H s hTC f conj mate hcs hct hm₀ hk.choose.1 hk.choose.2⟩
  else ⟨[], [], SymPlGH.Evaluation.Odd.Record.Expr.id []⟩

/-- **The gate at the key of a typed letter and a state is their gate.** -/
theorem routeGateSigOfKey_key (y : Letter) (M : ℕ) :
    routeGateSigOfKey TD H s hTC f conj mate hcs hct hm₀ (routeLetterKey V κ.names cur m₀ y M) =
      ⟨_, _, routeGate TD H s hTC f conj mate hcs hct hm₀ y M⟩ := by
  have hk : ∃ p : Letter × ℕ, routeLetterKey V κ.names cur m₀ p.1 p.2 = routeLetterKey V κ.names cur m₀ y M :=
    ⟨(y, M), rfl⟩
  unfold routeGateSigOfKey
  rw [dite_eq_left hk]
  exact routeGate_sigma_congr TD H s hTC f conj mate hcs hct hm₀ hk.choose_spec

/-- **The keys of the gates**: the keys of the typed letters and the states with the labels. -/
def routeGateKeys : List ((Letter × ℕ × ℕ) × (TD.datum f conj).Perms) :=
  (routeLetterKeys V κ.names).flatMap fun k =>
    (Finset.univ : Finset (TD.datum f conj).Perms).toList.map fun h => (k, h)

omit [StarRing L.K] in
/-- Every letter key with a twist is a gate key of the route. -/
theorem mem_routeGateKeys (y : Letter) (M : ℕ) (h : (TD.datum f conj).Perms) :
    (routeLetterKey V κ.names cur m₀ y M, h) ∈ routeGateKeys TD f conj :=
  List.mem_flatMap.mpr ⟨_, routeLetterKey_mem κ.names cur m₀ y M,
    List.mem_map.mpr ⟨h, Finset.mem_toList.mpr (Finset.mem_univ h), rfl⟩⟩

/-- The entry of the gate at a key and a label. -/
def routeGateVal (p : (Letter × ℕ × ℕ) × (TD.datum f conj).Perms) : Pt.LEntry :=
  lentryOfSig ML Pt LB.wt (routeGateSigOfKey TD H s hTC f conj mate hcs hct hm₀ p.1) p.2

/-- The gate value at a letter key is the gate of the letter. -/
theorem routeGateVal_key (y : Letter) (M : ℕ) (h : (TD.datum f conj).Perms) :
    routeGateVal TD H s hTC f conj mate hcs hct hm₀ ML Pt LB (routeLetterKey V κ.names cur m₀ y M, h) =
      routeGateE TD H s hTC f conj mate hcs hct hm₀ ML Pt LB y M h := by
  simp only [routeGateVal, routeGateSigOfKey_key, routeGateE]

/-- **The entries of the gates as a program**: the table of the entries at the keys and the labels, at the key of the
typed letter and the state. -/
def routeGateEP (curProgram : Program ℕ Bool NB BB) : Program (Letter × ℕ × (TD.datum f conj).Perms) Pt.LEntry
    (prodBitEncoding letterBits (prodBitEncoding NB permsBits)) (plBits Pt LB) :=
  let I := prodBitEncoding letterBits (prodBitEncoding NB (permsBits (R := TD.datum f conj)))
  let y : Program _ Letter I letterBits := projectFirst _ _
  let M : Program _ ℕ I NB := (projectFirst _ _).comp (projectSecond _ _)
  let h : Program _ (TD.datum f conj).Perms I permsBits := (projectSecond _ _).comp (projectSecond _ _)
  (fixedFiniteValueTableProgram (prodBitEncoding (prodBitEncoding letterBits (prodBitEncoding NB NB)) permsBits)
      (plBits Pt LB) (routeGateKeys TD f conj) (routeGateVal TD H s hTC f conj mate hcs hct hm₀ ML Pt LB) none).comp
    (((routeLetterKeyProgram V κ.names m₀ curProgram).comp (y.fanout M)).fanout h)

/-- **The program gives the entry of the gate at every typed letter, state and label** (the hypothesis `hgate` of the
walk). -/
theorem routeGateEP_run {curProgram : Program ℕ Bool NB BB} (hcur : ∀ n, curProgram.run n = true ↔ cur n) (y : Letter) (M : ℕ)
    (h : (TD.datum f conj).Perms) :
    (routeGateEP TD H s hTC f conj mate hcs hct hm₀ ML Pt LB curProgram).run (y, M, h) =
      routeGateE TD H s hTC f conj mate hcs hct hm₀ ML Pt LB y M h := by
  simp only [routeGateEP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    routeLetterKeyProgram_run hcur]
  rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_routeGateKeys TD f conj y M h), routeGateVal_key]

/-- The bound of the weights of the entries of the gates: the sum of the weights of the table. -/
def routeGateWB : ℕ :=
  ((routeGateKeys TD f conj).map fun p => Pt.plw LB.wt (routeGateVal TD H s hTC f conj mate hcs hct hm₀ ML Pt LB p)).sum

/-- **The entries of the gates weigh at most `routeGateWB`** (the hypothesis `hGw` of the walk). -/
theorem plw_routeGateE_le (y : Letter) (M : ℕ) (h : (TD.datum f conj).Perms) :
    Pt.plw LB.wt (routeGateE TD H s hTC f conj mate hcs hct hm₀ ML Pt LB y M h) ≤
      routeGateWB TD H s hTC f conj mate hcs hct hm₀ ML Pt LB := by
  rw [← routeGateVal_key]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, mem_routeGateKeys TD f conj y M h, rfl⟩)

end Gates

end SymPlGH.Record.Direct
