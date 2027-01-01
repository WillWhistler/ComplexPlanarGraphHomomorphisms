module

public import SymPlGH.Even.Direct.Route.RouteBentTyped
public import SymPlGH.Even.Direct.Route.RouteTransportDirs
public import SymPlGH.Even.Direct.Lifted.LiftedGateRange
public import SymPlGH.Evaluation.Odd.Record.Row.RowMapSig
public import SymPlGH.Even.Direct.LiftSelTyped
public import SymPlGH.Even.Direct.Typed.TypedImageSel

/-!
# The rows of the bent strip of a transport of the route at its lift

Lemma 14.37 (a transport with its current arguments read at two bounded ends
is the bent strip of its travelling word, read off at the old current; the probe rows of the enlarged
disks) and Lemma 14.36 (at a bounded part of the boundary the direction classes at a column are the classes of the map
sending a tuple to the representative of the row), read in the labelled frame of Lemma 14.24.

The bent strip of a transport visit at its lift `l` is a node of the route (`TransportStripRows`): the bent strip of
the route in the signature with the mirrors of its coupon types (`routeBentM`), whose typed image at `l` is an
expression `Sv` of the typed datum (the bent strip of the transport node, `sigma_typedImage_routeBent_key`). A
consistent labelling of `Sv` carried to the typed image and back through the typed labels (`routeBentLab`) is a
labelling of the route node, consistent at the lift (`consistent_routeBentLab`) with the top label `1`
(`top_routeBentLab`); the value of the node at the lift at the list `1` is the value of its typed image
(`routeLifted_typedVal_routeBentM`, through `routeUnitL_toMirrors` and `typedVal_one_typedImage`), so its probe rows
at the strip selections are the probe rows of `Sv` (`mrow_routeBentM`). Every field of `TransportStripRows` follows
(`transportStripRows_of_key`), given the representation of the rows of `Sv` by the strip entries, the lines of the
strip selections and the legs of the reader layer of the output.

The probe row of the typed bent strip at the mirror of the travelling part of a selected input followed by a selected
output is represented by the letter updates from the identity of the inner current at the bounded read
(`represents_bentStripE`, Lemma 14.37: `stripE_trNest_spec_on`), the entry of the strip that the bent transport reads
off (`bentStripE`, the inner entry of `bentE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (Letter Word dualLetter OExpr Forced trW foldWord foldDual length_foldWord
  length_foldDual)

/-! ## The entry of the bent strip -/

section Entry

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- **The entry of the bent strip at a selected word of its output** (Lemma 14.37): the letter updates through the
travelling word read from the right, from the identity of the inner current at its selected letter, the far
selections the first letters of the selected word and the dual selections its letters after the inner current read
from the end; the entry that the bent transport `bentE` reads off at the old current. -/
def bentStripE (tr : Letter → ℕ → ℕ) (P : ProbeTables M hsize Λ val) (gateE : Letter → ℕ → R.Perms → P.LEntry)
    (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry) (Y : Word) (N : ℕ)
    (τ : SelWord R) (col : Fin M.blocks) : P.Entry :=
  stripE tr P gateE idE (fun c₁ => match τ.drop Y.length with
    | m :: _ => idE m 1 c₁
    | [] => none) 1 Y.reverse N (τ.take Y.length) (τ.drop (Y.length + 1)).reverse 1 col

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}

/-- **The entry of the bent strip represents its probe row** (Lemma 14.37): at the mirror `ν` of the
travelling part of a selected input followed by a selected output `sv`, the letter updates from the identity of the
inner current at the first letter of `sv` represent the probe row of the nested subdivision, under the specifications
of the gate entries at the letters of `Q` and of the identity entries, and the bank of the levels of the nested
subdivision; the letters of `Y` satisfy `Q`, at which the letter transports are natural. -/
theorem represents_bentStripE (P : ProbeTables M hsize Λ val) (ML : MultLines M hsize)
    {gateE : Letter → ℕ → R.Perms → P.LEntry}
    {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry}
    (hFcup : ∀ N y, Forced R laws (cupG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (hgateE : ∀ (y : Letter), Q y → ∀ (M' : ℕ) (h : R.Perms)
      (ℓg : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG y M')),
      R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG y M') ℓg →
      P.LRepresents (gateE y M' h) ([lo (tr y M') (dualLetter y)] ++ ([cl (tr y M')] ++ [lo M' y]))
        (ML.lmat (trGate lo cl tr tp tin tout cupG y M') ℓg h))
    (hidE : ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      P.Represents (idE s t c) (ML.prow (Expr.id [s.1]) 1 t [s] rfl c))
    (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y)
    (hlF : LineExpr M (SymPlGH.Record.Direct.transportFoldS lo cl tr tp tin tout Y N))
    (hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2))
    (hSB : PortNest.StripBank (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      (portW := fun M => [cl M]) (trGate lo cl tr tp tin tout cupG) ML P Y.reverse N
      (Expr.id [cl (innerPort tr Y.reverse N)]) 1)
    (ν sv : SelWord R) (hνl : ν.letters = foldDual lo tr Y N)
    (ev : sv.letters = cl (trW tr Y N) :: foldWord lo tr Y N)
    (eνs : SelWord.letters (ν ++ sv) = PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      Y.reverse N [cl (innerPort tr Y.reverse N)])
    (ℓ₀ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N))
    (hc₀ : R.ConsistentNode laws (trNest lo cl tr tp tin tout cupG Y N) ℓ₀) (col : Fin M.blocks) :
    P.Represents (bentStripE tr P gateE idE Y N (ν ++ sv) col)
      (ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1 (ν ++ sv) eνs col) := by
  have hνlen : ν.length = Y.length := by
    have h1 := congrArg List.length hνl
    simpa only [SelWord.letters, List.length_map, length_foldDual] using h1
  cases sv with
  | nil => simp [SelWord.letters] at ev
  | cons m rest =>
      simp only [SelWord.letters, List.map_cons, List.cons.injEq] at ev
      obtain ⟨hm1, hrestL⟩ := ev
      have hio := LineExpr.letters hlF
      have eC : SelWord.letters [m] = [cl (innerPort tr Y.reverse N)] := by
        simp [SelWord.letters, hm1, innerPort_reverse]
      have hlC : ∀ x ∈ ([m] : SelWord R), M.isLine x.1 := fun x hx => by
        rw [List.mem_singleton.mp hx, hm1]
        exact hio.2 _ List.mem_cons_self
      have hds : (rest.reverse).map Sigma.fst = (foldWord lo tr Y N).reverse := by
        rw [List.map_reverse, hrestL]
      have key := stripE_trNest_spec_on (P := P) (ML := ML) (gateE := gateE) (idE := idE) hFcup natural hgateE hidE
        Y N hY (isLine_foldDual Y N hcupY) (fun x hx => hio.1 x (List.mem_append_left _ hx)) [m] eC hlC
        (fun c₁ => idE m 1 c₁)
        (fun c₁ => idE_inner_rep (P := P) (ML := ML) (idE := idE) hidE _ m (by rw [hm1, innerPort_reverse]) c₁)
        hSB ℓ₀ hc₀ ν rest.reverse hνl hds 1 (fun _ => rfl) col
      have hrlen : ν.length = rest.reverse.length := by
        have h2 := congrArg List.length hrestL
        simp only [List.length_map, length_foldWord] at h2
        rw [List.length_reverse, h2, hνlen]
      have hsvC : stripSel ν rest.reverse [m] = ν ++ (m :: rest) := by
        rw [stripSel_eq _ _ _ hrlen, List.reverse_reverse, List.singleton_append]
      rw [MultLines.prow_sv_congr ML _ ℓ₀ 1 hsvC (ev' := eνs) col] at key
      have hE : bentStripE tr P gateE idE Y N (ν ++ m :: rest) col =
          stripE tr P gateE idE (fun c₁ => idE m 1 c₁) 1 Y.reverse N ν rest.reverse 1 col := by
        unfold bentStripE
        rw [List.drop_append_of_le_length (by rw [hνlen]), List.drop_of_length_le (by rw [hνlen]), List.nil_append,
          List.take_append_of_le_length (by rw [hνlen]), List.take_of_length_le (by rw [hνlen]),
          show Y.length + 1 = ν.length + 1 by rw [hνlen], ← List.drop_drop, List.drop_left]
        rfl
      rw [hE]
      exact key

end Entry

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn IsOnes)

/-! ## Labellings along expressions equal with their words -/

section Sigma

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A labelling carried to an expression equal with its words.** -/
def labelsOfSigma {u v u' v' : List (Fin R.letters)} {e : OExpr R.signature u v} {e' : OExpr R.signature u' v'}
    (hE : (⟨u, v, e⟩ : Σ u v, OExpr R.signature u v) = ⟨u', v', e'⟩)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e) :
    SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e' :=
  Eq.rec (motive := fun p _ => SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount p.2.2) ℓ hE

/-- Recasting the labels along an equal expression keeps consistency. -/
theorem consistent_labelsOfSigma {u v u' v' : List (Fin R.letters)} {e : OExpr R.signature u v}
    {e' : OExpr R.signature u' v'} (hE : (⟨u, v, e⟩ : Σ u v, OExpr R.signature u v) = ⟨u', v', e'⟩)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e) :
    R.ConsistentNode laws e' (labelsOfSigma hE ℓ) ↔ R.ConsistentNode laws e ℓ := by
  cases hE
  rfl

/-- Recasting the labels along an equal expression keeps the top label. -/
theorem topLabel_labelsOfSigma {u v u' v' : List (Fin R.letters)} {e : OExpr R.signature u v}
    {e' : OExpr R.signature u' v'} (hE : (⟨u, v, e⟩ : Σ u v, OExpr R.signature u v) = ⟨u', v', e'⟩)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e) :
    R.topLabel e' (labelsOfSigma hE ℓ) = R.topLabel e ℓ := by
  cases hE
  rfl

/-- Recasting the labels along an equal expression keeps the rows. -/
theorem prow_labelsOfSigma {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    {u v u' v' : List (Fin R.letters)} {e : OExpr R.signature u v}
    {e' : OExpr R.signature u' v'} (hE : (⟨u, v, e⟩ : Σ u v, OExpr R.signature u v) = ⟨u', v', e'⟩)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sw : SelWord R)
    (ev : sw.letters = v) (ev' : sw.letters = v') (c : Fin M.blocks) :
    ML.prow e' (labelsOfSigma hE ℓ) h sw ev' c = ML.prow e ℓ h sw ev c := by
  cases hE
  rfl

/-- A consistent labelling stays consistent along an equality of labellings. -/
theorem consistent_of_labels_eq {u v : List (Fin R.letters)} {e : OExpr R.signature u v}
    {ℓ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e} (h : ℓ = ℓ')
    (hc : R.ConsistentNode laws e ℓ) : R.ConsistentNode laws e ℓ' :=
  h ▸ hc

/-- The probe rows of equal matrices are equal. -/
theorem mrow_congr_mat {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    {u v : List (Fin R.letters)} {V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (h : V = V') (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks) :
    ML.mrow V sv ev c = ML.mrow V' sv ev c := by
  rw [h]

/-- **The probe row of a node of the datum at the twist `1` is the probe row of its value at the unit.** -/
theorem prow_one_eq_mrow {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    {u v : List (Fin R.letters)} (e : OExpr R.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e) (sv : SelWord R) (ev : sv.letters = v)
    (c : Fin M.blocks) : ML.prow e ℓ 1 sv ev c = ML.mrow (R.unitOf laws e ℓ) sv ev c := by
  rw [ML.prow_eq_mrow, laws.slotAction_one, Matrix.one_kronecker_one, Matrix.mul_one]

/-- The probe rows of a matrix do not depend on the proof of the letters of equal selected words. -/
theorem mrow_sv_congr {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    {u v : List (Fin R.letters)} (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    {sv sv' : SelWord R} (hs : sv = sv') (ev : sv.letters = v) (ev' : sv'.letters = v) (c : Fin M.blocks) :
    ML.mrow V sv ev c = ML.mrow V sv' ev' c := by
  subst hs
  rfl

end Sigma

/-! ## Values at the lifts along equal values at the unit -/

section TypedVal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S S' : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K}

/-- **The values of two nodes at the lifts in typed coordinates agree when their values at the unit do.** -/
theorem typedVal_eq_of_unitL (laws : R.Laws) (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (lin ρ : H) {u v : List (Fin n)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr S u v) (e' : SymPlGH.Evaluation.Odd.Record.Expr S' u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms readers e)
    (ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms readers e')
    (hU : T.unitL laws mat A readers hreaders ρ e ℓ = T.unitL laws mat' A readers hreaders ρ e' ℓ') (h : R.Perms)
    (t : H) :
    T.typedVal laws mat A readers hreaders lin ρ e ℓ h t = T.typedVal laws mat' A readers hreaders lin ρ e' ℓ' h t := by
  unfold LiftedLetters.typedVal
  rw [hU]

end TypedVal

/-! ## The labels of the bent strip of the route at a transport lift -/

section Rows

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (laws : (TD.datum f conj).Laws)
  (A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms)
  (readers : Fin (2 * κ.names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)

/-- **The labels of the bent strip of the route carried from a labelling of an expression equal to its typed
image** (Lemmas 13.27 and 14.24): the labelling carried to the typed image, read back through the typed labels. -/
def routeBentLab (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀) (l : Equiv.Perm V) {uS vS : List (Fin (TD.datum f conj).letters)}
    {Sv : OExpr (TD.datum f conj).signature uS vS}
    (hkey : (⟨uS, vS, Sv⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)⟩)
    (ℓS : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount Sv) :
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (routeBent H f conj Y₀ N₀) :=
  (LiftedLetters.typedLabels I (G := (TD.datum f conj).Perms) readers hreaders l (routeBent H f conj Y₀ N₀)
    (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)).symm (labelsOfSigma hkey ℓS)

/-- **The labels of the node of the bent strip of the route in the signature with mirrors.** -/
def routeBentLabM (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀) (l : Equiv.Perm V)
    {uS vS : List (Fin (TD.datum f conj).letters)} {Sv : OExpr (TD.datum f conj).signature uS vS}
    (hkey : (⟨uS, vS, Sv⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)⟩)
    (ℓS : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount Sv) :
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (routeBentM H f conj Y₀ N₀) :=
  SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (TD.datum f conj).Perms readers (C₀.datum f conj).embedIdx
    (C₀.datum f conj).input_embedIdx (C₀.datum f conj).output_embedIdx (routeBent H f conj Y₀ N₀)
    (routeBentLab TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS)

/-- The typed labels of the carried labelling are the carried labelling. -/
theorem typedLabel_routeBentLab (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀) (l : Equiv.Perm V)
    {uS vS : List (Fin (TD.datum f conj).letters)} {Sv : OExpr (TD.datum f conj).signature uS vS}
    (hkey : (⟨uS, vS, Sv⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)⟩)
    (ℓS : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount Sv) :
    LiftedLetters.typedLabel I readers hreaders l (routeBent H f conj Y₀ N₀)
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)
        (routeBentLab TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS) =
      labelsOfSigma hkey ℓS :=
  Equiv.apply_symm_apply _ _

/-- **The carried labelling is consistent at the lift** (Lemmas 13.27 and 14.24) when the labelling of `Sv` is
consistent, the twist at the unit lift being the identity. -/
theorem consistent_routeBentLabM (hA : TwistLaws (TD.datum f conj) A act) (hact1 : ∀ g, act 1 g = g)
    (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀) (l : Equiv.Perm V)
    {uS vS : List (Fin (TD.datum f conj).letters)} {Sv : OExpr (TD.datum f conj).signature uS vS}
    (hkey : (⟨uS, vS, Sv⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)⟩)
    (ℓS : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount Sv)
    (hcS : (TD.datum f conj).ConsistentNode laws Sv ℓS) :
    (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMatM C₀ f conj) A act readers l (routeBentM H f conj Y₀ N₀)
      (routeBentLabM TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS) := by
  refine ((routeLifted TD f conj s).cons_mapSig (C₀.datum f conj).embedIdx (C₀.datum f conj).input_embedIdx
    (C₀.datum f conj).output_embedIdx (C₀.datum f conj).signatureMat_embedIdx A l (routeBent H f conj Y₀ N₀)
    _).mpr ?_
  refine (LiftedLetters.liftConsistentNode_iff_typed I laws readers hreaders A hA.one act hact1 l
    (routeBent H f conj Y₀ N₀) (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀) _).mpr ?_
  exact consistent_of_labels_eq
    (typedLabel_routeBentLab TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS).symm
    ((consistent_labelsOfSigma hkey ℓS).mpr hcS)

/-- **The carried labelling has the top label `1`** when `Sv` is forced and its labelling consistent. -/
theorem top_routeBentLabM (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀) (l : Equiv.Perm V)
    {uS vS : List (Fin (TD.datum f conj).letters)} {Sv : OExpr (TD.datum f conj).signature uS vS}
    (hkey : (⟨uS, vS, Sv⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)⟩)
    (hF : Forced (TD.datum f conj) laws Sv)
    (ℓS : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount Sv)
    (hcS : (TD.datum f conj).ConsistentNode laws Sv ℓS) :
    SymPlGH.Evaluation.Odd.Record.Expr.top (routeBentM H f conj Y₀ N₀)
      (routeBentLabM TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS) = 1 := by
  have h1 := SymPlGH.Evaluation.Odd.Record.Expr.top_labelsMap (C₀.datum f conj).embedIdx
    (C₀.datum f conj).input_embedIdx (C₀.datum f conj).output_embedIdx (routeBent H f conj Y₀ N₀)
    (routeBentLab TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS)
  have h2 := LiftedLetters.top_typedImage I readers hreaders l (routeBent H f conj Y₀ N₀)
    (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)
    (routeBentLab TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS)
  have h2' := (congrArg (SymPlGH.Evaluation.Odd.Record.Expr.top (LiftedLetters.typedImage I l
    (routeBent H f conj Y₀ N₀) (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)))
    (typedLabel_routeBentLab TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS).symm).trans h2
  have h3 := (TD.datum f conj).topLabel_eq_top _ (labelsOfSigma hkey ℓS)
  have h3' := (topLabel_forced Sv ℓS hF hcS).symm.trans ((topLabel_labelsOfSigma hkey ℓS).symm.trans h3)
  exact h1.trans (h2'.symm.trans h3'.symm)

/-- **The value of the node of the bent strip of the route at the lift in typed coordinates is the value at the unit
of its typed image** (Lemma 14.24): at the list `1`, the signature with mirrors keeping the matrices of the
coupons (`routeUnitL_toMirrors`) and the node being untwisted (`typedVal_one_typedImage`). -/
theorem routeLifted_typedVal_routeBentM (hA : TwistLaws (TD.datum f conj) A act) (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀)
    (l : Equiv.Perm V) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
      (routeBent H f conj Y₀ N₀)) :
    (routeLifted TD f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders
        (leftLift (routeLifted TD f conj s).σ [C₀.lo (N₀, false)] l) l (routeBentM H f conj Y₀ N₀)
        (SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (TD.datum f conj).Perms readers (C₀.datum f conj).embedIdx
          (C₀.datum f conj).input_embedIdx (C₀.datum f conj).output_embedIdx (routeBent H f conj Y₀ N₀) ℓ) 1 1 =
      (TD.datum f conj).unitOf laws (LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
          (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀))
        (LiftedLetters.typedLabel I readers hreaders l (routeBent H f conj Y₀ N₀)
          (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀) ℓ) := by
  exact (typedVal_eq_of_unitL (T := routeLifted TD f conj s) laws A readers hreaders _ l _ _ _ _
      (routeUnitL_toMirrors TD f conj s laws C₀ A readers hreaders l (routeBent H f conj Y₀ N₀) ℓ) 1 1).trans
    ((routeLifted TD f conj s).typedVal_one_typedImage I hA l (routeBent H f conj Y₀ N₀)
      (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀) ℓ)

/-- **The probe rows of the node of the bent strip of the route at the lift are those of the typed bent strip**
(Lemma 14.37 at the lifts): at the list `1`, at a selected word of the typed output word, with the carried labelling. -/
theorem mrow_routeBentM (hA : TwistLaws (TD.datum f conj) A act) {M : MoritaLines (TD.datum f conj) laws}
    {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀) (l : Equiv.Perm V)
    {uS vS : List (Fin (TD.datum f conj).letters)} {Sv : OExpr (TD.datum f conj).signature uS vS}
    (hkey : (⟨uS, vS, Sv⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)⟩)
    (ℓS : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount Sv)
    (sw : SelWord (TD.datum f conj))
    (ev : sw.letters = (routeLifted TD f conj s).word
      (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
        Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)])
      (leftLift (routeLifted TD f conj s).σ
        (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
          Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)]) l))
    (evS : sw.letters = vS) (col : Fin M.blocks) :
    ML.mrow ((routeLifted TD f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders
        (leftLift (routeLifted TD f conj s).σ [C₀.lo (N₀, false)] l) l (routeBentM H f conj Y₀ N₀)
        (routeBentLabM TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS) 1 1) sw ev col =
      ML.prow Sv ℓS 1 sw evS col := by
  have h1 := (routeLifted_typedVal_routeBentM TD H s f conj hcs hct mate I laws A act readers hreaders hA Y₀ hN₀ l
    (routeBentLab TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS)).trans
    (congrArg ((TD.datum f conj).unitOf laws (LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
      (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)))
      (typedLabel_routeBentLab TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS))
  exact (mrow_congr_mat ML h1 sw ev col).trans ((prow_one_eq_mrow ML _ _ sw ev col).symm.trans
    (prow_labelsOfSigma ML hkey ℓS 1 sw evS ev col))

end Rows

/-! ## The rows of the bent strip of a transport visit -/

section Assembly

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (laws : (TD.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (TD.datum f conj) laws q)
  (A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms)
  (readers : Fin (2 * κ.names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (TD.datum f conj) laws (routeLifted TD f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)
  {M : MoritaLines (TD.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val) {N : ℕ}
  (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (un : Fin (TD.datum f conj).letters → Fin (2 * κ.names.length))
  (hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a)

include hunlo in
/-- **The untyped selected word of a selected word of the typed bent strip has the letters of the bent strip of the
route** (Lemma 13.25): the typed bent strip has the typed output word of its typed image. -/
theorem letters_untypeSel_routeBent (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀) (l : Equiv.Perm V)
    {uS vS : List (Fin (TD.datum f conj).letters)} {Sv : OExpr (TD.datum f conj).signature uS vS}
    (hkey : (⟨uS, vS, Sv⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)⟩)
    (sw : SelWord (TD.datum f conj)) (hsw : sw.letters = vS) :
    TSel.letters (untypeSel readers un hun sw) =
      PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
        Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)] := by
  have hv : vS = (routeLifted TD f conj s).word
      (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
        Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)])
      (leftLift (routeLifted TD f conj s).σ
        (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
          Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)]) l) :=
    congrArg (fun p : Σ u v, OExpr (TD.datum f conj).signature u v => p.2.1) hkey
  rw [letters_untypeSel, hsw, hv]
  exact map_un_word (routeLifted TD f conj s) un hunlo _ _

include hunlo in
/-- **The probe rows of the bent strip of a transport visit at its lift are the rows of the typed bent strip** at the
strip selections (the field `hx` of `TransportStripRows`). -/
theorem mrow_routeBentM_sel (hA : TwistLaws (TD.datum f conj) A act) (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀)
    (l : Equiv.Perm V) {uS vS : List (Fin (TD.datum f conj).letters)} {Sv : OExpr (TD.datum f conj).signature uS vS}
    (hkey : (⟨uS, vS, Sv⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)⟩)
    (ℓS : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount Sv)
    (sw : SelWord (TD.datum f conj)) (hsw : sw.letters = vS) (col : Fin M.blocks) :
    ML.mrow ((routeLifted TD f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders
        (leftLift (routeLifted TD f conj s).σ [C₀.lo (N₀, false)] l) l (routeBentM H f conj Y₀ N₀)
        (routeBentLabM TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS) 1 1)
      ((routeLifted TD f conj s).selWord readers hreaders (untypeSel readers un hun sw)
        (leftLift (routeLifted TD f conj s).σ
          (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y)
            (routeTr κ) Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)]) l))
      ((routeLifted TD f conj s).letters_selWord readers hreaders (untypeSel readers un hun sw) _
        (letters_untypeSel_routeBent TD H s f conj hcs hct mate I readers un hun hunlo Y₀ hN₀ l hkey sw hsw)) col =
      ML.prow Sv ℓS 1 sw hsw col := by
  have hv : vS = (routeLifted TD f conj s).word
      (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
        Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)])
      (leftLift (routeLifted TD f conj s).σ
        (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
          Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)]) l) :=
    congrArg (fun p : Σ u v, OExpr (TD.datum f conj).signature u v => p.2.1) hkey
  have hsel := selWord_untypeSel (routeLifted TD f conj s) readers hreaders un hun hunlo sw _ _ (hsw.trans hv)
  exact (mrow_sv_congr ML _ hsel _ (hsw.trans hv) col).trans
    (mrow_routeBentM TD H s f conj hcs hct mate I laws A act readers hreaders hA ML Y₀ hN₀ l hkey ℓS sw
      (hsw.trans hv) hsw col)

include hunlo in
/-- **The rows of the bent strip of a transport visit** (Lemma 14.37 at the lifts; Lemma 14.24):
`TransportStripRows` at the lift `l` of the visit and its reached columns, the node the bent strip of the route in the
signature with mirrors, when its typed image at `l` is an expression `Sv` of the typed datum (`hkey`), forced, with a
consistent labelling `ℓS`, whose probe rows at the list `1` at the strip selections `sel` are represented by the strip
entries `ent`, the strip selections being of line letters and the legs of the reader layer of the output commuting with
the Mal'tsev operation; the twist at the unit lift acts as the identity. -/
def transportStripRows_of_key (hA : TwistLaws (TD.datum f conj) A act) (hact1 : ∀ g, act 1 g = g)
    (hmal : IsMalTsev op) (Y₀ : Word) {N₀ : ℕ} (hN₀ : cur N₀) (l : Equiv.Perm V)
    {uS vS : List (Fin (TD.datum f conj).letters)} (Sv : OExpr (TD.datum f conj).signature uS vS)
    (hkey : (⟨uS, vS, Sv⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I l (routeBent H f conj Y₀ N₀)
        (untwisted_routeBent TD H s f conj hcs hct mate Y₀ hN₀)⟩)
    (hF : Forced (TD.datum f conj) laws Sv)
    (ℓS : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount Sv)
    (hcS : (TD.datum f conj).ConsistentNode laws Sv ℓS)
    (sel : (Fin N → Fin q) → SelWord (TD.datum f conj)) (hsel : ∀ z, (sel z).letters = vS)
    (ent : Fin M.blocks → (Fin N → Fin q) → P.Entry)
    (hent : ∀ col z, (routeLifted TD f conj s).Reached M l col → D z →
      P.Represents (ent col z) (ML.prow Sv ℓS 1 (sel z) (hsel z) col))
    (hl : ∀ z, D z → ∀ x ∈ sel z, M.isLine x.1)
    (hreads : (routeLifted TD f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op l
      (readsOn (S := routeSignatureM C₀ f conj)
        (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
          Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)])) D
      (fun z => selReadsLabelsOn _ (untypeSel readers un hun (sel z))
        (letters_untypeSel_routeBent TD H s f conj hcs hct mate I readers un hun hunlo Y₀ hN₀ l hkey (sel z)
          (hsel z)))) :
    TransportStripRows TD f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l
      (fun col => (routeLifted TD f conj s).Reached M l col) ent
      (fun col z => ML.prow Sv ℓS 1 (sel z) (hsel z) col) where
  u := [C₀.lo (N₀, false)]
  v := PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
    Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)]
  eN := routeBentM H f conj Y₀ N₀
  ν := Classical.choose (SymPlGH.Evaluation.Odd.Record.Expr.exists_isOnes (G := (TD.datum f conj).Perms)
    (readers := readers) (Bend.cupW K.dual K.cupE [C₀.lo (N₀, false)])
    (SymPlGH.Evaluation.Odd.Record.Expr.forcedBy_cupW K.dual K.cupE K.forcedBy_cupE [C₀.lo (N₀, false)]))
  hν := Classical.choose_spec (SymPlGH.Evaluation.Odd.Record.Expr.exists_isOnes (G := (TD.datum f conj).Perms)
    (readers := readers) (Bend.cupW K.dual K.cupE [C₀.lo (N₀, false)])
    (SymPlGH.Evaluation.Odd.Record.Expr.forcedBy_cupW K.dual K.cupE K.forcedBy_cupE [C₀.lo (N₀, false)]))
  tv := fun z => untypeSel readers un hun (sel z)
  htv := fun z => letters_untypeSel_routeBent TD H s f conj hcs hct mate I readers un hun hunlo Y₀ hN₀ l hkey (sel z)
    (hsel z)
  ℓ₀ := fun _ => routeBentLabM TD H s f conj hcs hct mate I readers hreaders Y₀ hN₀ l hkey ℓS
  hcons := fun _ _ => consistent_routeBentLabM TD H s f conj hcs hct mate I laws A act readers hreaders hA hact1 Y₀ hN₀
    l hkey ℓS hcS
  hcomm := (routeLifted TD f conj s).commutingLegs_const hreaders CL code hr (routeMatM C₀ f conj) A op D hmal l _ _
    _ (fun _ _ => rfl)
  hreads := hreads
  hl := fun z hz x hx => by
    have hv : vS = (routeLifted TD f conj s).word
        (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y)
          (routeTr κ) Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)])
        (leftLift (routeLifted TD f conj s).σ
          (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y)
            (routeTr κ) Y₀.reverse N₀ [C₀.lo (innerPort (routeTr κ) Y₀.reverse N₀, false)]) l) :=
      congrArg (fun p : Σ u v, OExpr (TD.datum f conj).signature u v => p.2.1) hkey
    rw [selWord_untypeSel (routeLifted TD f conj s) readers hreaders un hun hunlo (sel z) _ _
      ((hsel z).trans hv)] at hx
    exact hl z hz x hx
  htop := fun _ _ => top_routeBentLabM TD H s f conj hcs hct mate I laws readers hreaders Y₀ hN₀ l hkey hF ℓS hcS
  hreach := fun _ h => h
  hrep := fun col z hcol hz => by
    rw [mrow_routeBentM_sel TD H s f conj hcs hct mate I laws A act readers hreaders ML un hun hunlo hA Y₀ hN₀ l hkey
      ℓS (sel z) (hsel z) col]
    exact hent col z hcol hz
  hx := fun col z _ _ => mrow_routeBentM_sel TD H s f conj hcs hct mate I laws A act readers hreaders ML un hun hunlo
    hA Y₀ hN₀ l hkey ℓS (sel z) (hsel z) col

end Assembly

end SymPlGH.Record.Direct
