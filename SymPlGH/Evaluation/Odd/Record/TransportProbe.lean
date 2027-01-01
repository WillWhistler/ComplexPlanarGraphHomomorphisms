module

public import SymPlGH.Evaluation.Odd.Record.TransportNest
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRows
public import SymPlGH.Evaluation.Odd.Record.RowsSelected
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-!
# The probe rows of the bent transport and their read-off at the current

Lemma 14.37 (the inner disk is the identity of `M` read at its end
position, `W^v` is bent out, and the incoming `N` leg is restricted at its own position, a bounded operation),
Lemma 13.25.

The bent transport read at its whole output (`trBent`) has one input letter, the current. Its probe rows at an output
selected word carrying the positions of its readers are those of the nested subdivision (`MultLines.prow_trBent`): the
readers are absorbed by the selected output (`MultLines.prow_comp_readsOn`) and the cast to the words of the bend does
not change the term (`MultLines.prow_trNestW`). The probe entry of the nested subdivision is computed by the letter
updates `stripE` from the entry of the identity of the inner current at its slot (`stripE_trNest_spec`, the
subdivision with letters read at the running currents), and the full row of the bent transport at the twist `1` is the
read-off of that entry at the selected current (`readE_trBent_spec`). At every twist the entry `bentE` represents the
full row (`bentE_spec`). The steps of the bent transport are the current and the letter at every gate, from the right
end of the word (`trSteps`); the line conditions on the cups are taken along them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (Letter Word dualLetter castTarget OExpr Forced trW readsOn readsPos transportFoldS
  transportLeafS foldWord foldWordR foldDual reverse_foldWordR reverse_foldWord length_foldWord length_foldDual
  foldWord_snoc)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The steps of the bent transport -/

/-- **The steps of the bent transport through `Y`**: the current and the letter at every gate, from the right end of the
word. -/
def trSteps (tr : Letter → ℕ → ℕ) (Y : Word) (N : ℕ) : List (ℕ × Letter) :=
  PortNest.lettersAt tr (fun y M => (M, y)) Y.reverse N

/-! ## Probe rows of a map read at its output -/

/-- The full row read off a probe row does not depend on the proof of the letters of the input selected word. -/
theorem MoritaLines.readRow_congr_word (hsize : ∀ b, 0 < M.size b) {u u' : List (Fin R.letters)} (su : SelWord R)
    (eu : su.letters = u) (eu' : su.letters = u') (c : Fin M.blocks) (G : M.PRow) :
    M.readRow hsize su eu c G = M.readRow hsize su eu' c G := by
  subst eu
  subst eu'
  rfl

namespace MultLines

variable (ML : MultLines M hsize)

/-- **A map read at its whole output has, at an output selected word carrying the positions of the readers, the probe
rows of the map** (Lemma 14.37): the selected output absorbs the readers. -/
theorem prow_comp_readsOn {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp e (readsOn (S := R.signature) v)))
    (hc : R.ConsistentNode laws (Expr.comp e (readsOn v)) ℓ) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (hsv : R.Agree v (R.posOf sv) (readsPos v ℓ.2.2)) (c : Fin M.blocks) :
    ML.prow (Expr.comp e (readsOn v)) ℓ h sv ev c = ML.prow e ℓ.2.1 h sv ev c := by
  classical
  refine ML.prow_absorb _ _ ℓ ℓ.2.1 sv (fun y => ?_) h ev c
  rw [R.unitOf_comp laws _ _ ℓ hc, SymPlGH.Record.Direct.unitOf_readsOn laws v ℓ.2.2 hc.2.1,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := R.selAt laws v (R.posOf sv)), R.selAt_mul laws v]
  simp only [hsv, ↓reduceIte]

end MultLines

/-! ## The bent transport read at its output -/

section Bent

variable (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y])

/-- **The bent transport read at its whole output** (Lemmas 14.37 and 14.23): the nested subdivision followed by a layer
of readers on `Yᵛ N' Y`. -/
def trBent (Y : Word) (N : ℕ) :
    Expr R.signature [cl N] (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)) :=
  Expr.comp (trNestW lo cl tr tp tin tout cupG Y N) (readsOn _)

end Bent

section Rows

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}

/-- **The probe rows of the nested subdivision on the words of the bend are those of the nested subdivision.** -/
theorem MultLines.prow_trNestW (ML : MultLines M hsize) (Y : Word) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (trNestW lo cl tr tp tin tout cupG Y N)) :
    ∃ ℓ₀ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N),
      (R.ConsistentNode laws (trNestW lo cl tr tp tin tout cupG Y N) ℓ ↔
        R.ConsistentNode laws (trNest lo cl tr tp tin tout cupG Y N) ℓ₀) ∧
      ∀ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N))
        (c : Fin M.blocks),
        ML.prow (trNestW lo cl tr tp tin tout cupG Y N) ℓ h sv ev c =
          ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ h sv (ev.trans (trNest_words lo cl tr Y N).symm) c := by
  obtain ⟨ℓ₀, hiff, hterm⟩ := heq_termOf_castTarget (laws := laws) (trNest_words lo cl tr Y N)
    (trNest lo cl tr tp tin tout cupG Y N) ℓ
  exact ⟨ℓ₀, hiff, fun h sv ev c => ML.prow_congr_termOf _ _ (trNest_words lo cl tr Y N).symm ℓ ℓ₀ hterm h sv ev c⟩

/-- **The probe rows of the bent transport are those of the nested subdivision** (Lemma 14.37): at a
consistent labelling, at an output selected word carrying the positions of the readers. -/
theorem MultLines.prow_trBent (ML : MultLines M hsize) (Y : Word) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (trBent lo cl tr tp tin tout cupG Y N))
    (hc : R.ConsistentNode laws (trBent lo cl tr tp tin tout cupG Y N) ℓ) :
    ∃ ℓ₀ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N),
      R.ConsistentNode laws (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ ∧
      ∀ (h : R.Perms) (sv : SelWord R)
        (ev : sv.letters = foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)),
        R.Agree (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)) (R.posOf sv) (readsPos _ ℓ.2.2) →
        ∀ c : Fin M.blocks, ML.prow (trBent lo cl tr tp tin tout cupG Y N) ℓ h sv ev c =
          ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ h sv (ev.trans (trNest_words lo cl tr Y N).symm) c := by
  obtain ⟨ℓ₀, hiff, hrow⟩ := ML.prow_trNestW Y N ℓ.2.1
  exact ⟨ℓ₀, hiff.mp hc.1, fun h sv ev hsv c =>
    (ML.prow_comp_readsOn (trNestW lo cl tr tp tin tout cupG Y N) ℓ hc h sv ev hsv c).trans (hrow h sv ev c)⟩

variable (P : ProbeTables M hsize Λ val)

/-- An entry represents a probe row in the lines of the probe tables. -/
theorem ProbeTables.inLinesP_of_represents {x : P.Entry} {G : M.PRow} (hx : P.Represents x G) : InLinesP P.rep G := by
  obtain ⟨hx0, hxv⟩ := hx
  match x, hx0, hxv with
  | some none, _, hxv =>
      left
      rw [← hxv]
      rfl
  | some (some (g, r)), _, hxv =>
      right
      exact ⟨((val g : L.Kˣ) : L.K), r, (val g).ne_zero, hxv.symm⟩

variable (ML : MultLines M hsize) (gateE : Letter → ℕ → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)

/-- **The probe rows of an identity do not depend on the proof of its word.** -/
theorem MultLines.prow_id_congr {u u' : List (Fin R.letters)} (hu : u = u') (t : R.Perms) (sv : SelWord R)
    (ev : sv.letters = u) (ev' : sv.letters = u') (c : Fin M.blocks) :
    ML.prow (Expr.id u) 1 t sv ev c = ML.prow (Expr.id u') 1 t sv ev' c := by
  subst hu
  rfl

/-- **The letter updates represent the probe row of the nested subdivision of the bend** (Lemma 14.37):
from the entries of the identity of the inner current at a selected letter, under the specifications of the gate
entries of the letter transports at the letters of `Q` and of the identity entries, the lines of the letters of the
bend, and the bank of the levels; the letters of `Y` satisfy `Q`, at which the letter transports are natural. -/
theorem stripE_trNest_spec_on (hFcup : ∀ N y, Forced R laws (cupG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (hgateE : ∀ (y : Letter), Q y → ∀ (M' : ℕ) (h : R.Perms)
      (ℓg : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG y M')),
      R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG y M') ℓg →
      P.LRepresents (gateE y M' h) ([lo (tr y M') (dualLetter y)] ++ ([cl (tr y M')] ++ [lo M' y]))
        (ML.lmat (trGate lo cl tr tp tin tout cupG y M') ℓg h))
    (hidE : ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      P.Represents (idE s t c) (ML.prow (Expr.id [s.1]) 1 t [s] rfl c))
    (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y) (hfar : ∀ x ∈ foldDual lo tr Y N, M.isLine x)
    (hdual : ∀ x ∈ foldWord lo tr Y N, M.isLine x) (sC : SelWord R) (eC : sC.letters = [cl (innerPort tr Y.reverse N)])
    (hlC : ∀ s ∈ sC, M.isLine s.1) (xC : Fin M.blocks → P.Entry)
    (hxC : ∀ c₁, P.Represents (xC c₁) (ML.prow (Expr.id [cl (innerPort tr Y.reverse N)]) 1 1 sC eC c₁))
    (hbank : PortNest.StripBank (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      (portW := fun M => [cl M]) (trGate lo cl tr tp tin tout cupG) ML P Y.reverse N
      (Expr.id [cl (innerPort tr Y.reverse N)]) 1)
    (ℓ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N))
    (hc : R.ConsistentNode laws (trNest lo cl tr tp tin tout cupG Y N) ℓ)
    (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a)))
    (hfs : fs.map Sigma.fst = foldDual lo tr Y N) (hds : ds.map Sigma.fst = (foldWord lo tr Y N).reverse)
    (h : R.Perms) (hh : Y.reverse = [] → h = 1) (c : Fin M.blocks) :
    P.Represents (stripE tr P gateE idE xC 1 Y.reverse N fs ds h c)
      (ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ h (stripSel fs ds sC)
        (PortNest.letters_stripSel (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr Y.reverse N fs ds _ _
          hfs (hds.trans (reverse_foldWord lo tr Y N)) eC) c) := by
  have hds' : ds.map Sigma.fst = PortNest.lettersAt tr (fun y M => lo M y) Y.reverse N :=
    hds.trans (reverse_foldWord lo tr Y N)
  have hℓ : PortNest.nestCLab (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr (portW := fun M => [cl M])
      (trGate lo cl tr tp tin tout cupG) Y.reverse N (Expr.id [cl (innerPort tr Y.reverse N)]) ℓ = 1 :=
    PortNest.consistent_nestCLab (laws := laws) (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      (trGate lo cl tr tp tin tout cupG) Y.reverse N (Expr.id [cl (innerPort tr Y.reverse N)]) ℓ hc
  have hdualR : ∀ x ∈ PortNest.lettersAt tr (fun y M => lo M y) Y.reverse N, M.isLine x := by
    intro x hx
    apply hdual
    rw [← List.mem_reverse, reverse_foldWord]
    exact hx
  exact PortNest.stripE_spec_on (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
    (trGate lo cl tr tp tin tout cupG) ML P gateE idE xC 1 (fun _ _ => True) (fun _ _ _ _ _ => ⟨trivial, le_rfl⟩)
    (A := Q) (fun y hy M' ℓg hcg => topLabel_trGate hFcup (natural y hy M') ℓg hcg)
    (fun y hy M' h ℓg _ hcg => hgateE y hy M' h ℓg hcg) hidE
    sC eC hlC Y.reverse N (Expr.id [cl (innerPort tr Y.reverse N)]) 1 hfar hdualR trivial
    (fun y hy => hY y (List.mem_reverse.mp hy)) le_rfl hbank hxC ℓ hc hℓ fs ds hfs hds' h hh c

/-- **The identity entries at a selected letter of the inner current represent its identity.** -/
theorem idE_inner_rep (hidE : ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      P.Represents (idE s t c) (ML.prow (Expr.id [s.1]) 1 t [s] rfl c))
    (a : Fin R.letters) (m : Σ a : Fin R.letters, Fin (R.readerCount a)) (hm : m.1 = a) (c₁ : Fin M.blocks) :
    P.Represents (idE m 1 c₁) (ML.prow (Expr.id [a]) 1 1 [m] (by simp [SelWord.letters, hm]) c₁) := by
  rw [← ML.prow_id_congr (u := [m.1]) (by rw [hm]) 1 [m] rfl]
  exact hidE m 1 c₁

variable (W : WordLines M) (T : EvenTables M hsize Λ val) (Rd : ReadTables P T)

/-- **The full row of the bent transport is read off the probe entry of its nested subdivision** (Lemma 14.37):
at the twist `1`, at the input lines of the selected current and an output selected word of line letters carrying the
positions of the readers, when the entry represents the probe rows of the nested subdivision and the lines of the row
evaluator contain the read-offs of the probe representatives. -/
theorem readE_trBent_spec (Y : Word) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (trBent lo cl tr tp tin tout cupG Y N))
    (hc : R.ConsistentNode laws (trBent lo cl tr tp tin tout cupG Y N) ℓ)
    (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (hs : M.isLine s.1) (eu : SelWord.letters [s] = [cl N])
    (sv : SelWord R) (ev : sv.letters = foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N))
    (hl : ∀ x ∈ sv, M.isLine x.1)
    (hsv : R.Agree (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)) (R.posOf sv) (readsPos _ ℓ.2.2))
    (col : Fin M.blocks) (x : P.Entry)
    (hx : ∀ ℓ₀ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N),
      R.ConsistentNode laws (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ →
      P.Represents x (ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1 sv
        (ev.trans (trNest_words lo cl tr Y N).symm) col))
    (hreadT : ∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c' : Fin M.blocks) (r : Fin P.n),
      InLines T.rep (M.readRow hsize [x] rfl c' (P.rep r))) :
    T.Represents (Rd.readE s col x)
      (W.fullRowOf hsize (trBent lo cl tr tp tin tout cupG Y N) ℓ 1 [s] sv eu ev col) := by
  have hlu : ∀ x ∈ ([s] : SelWord R), M.isLine x.1 := by
    intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]
    exact hs
  obtain ⟨ℓ₀, hc₀, hrow⟩ := ML.prow_trBent Y N ℓ hc
  have hx₀ := hx ℓ₀ hc₀
  have bankT : InLines T.rep (M.readRow hsize [s] rfl col (ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1 sv
      (ev.trans (trNest_words lo cl tr Y N).symm) col)) := by
    rcases ProbeTables.inLinesP_of_represents P hx₀ with h0 | ⟨a, r, _, ha⟩
    · rw [h0, M.readRow_zero]
      exact Or.inl rfl
    · rw [ha, M.readRow_smul]
      exact inLines_smul_of a (hreadT s col r)
  rw [ML.fullRowOf_eq_readRow W _ ℓ [s] sv eu ev hlu hl col, hrow 1 sv ev hsv col,
    MoritaLines.readRow_congr_word hsize [s] eu rfl]
  exact Rd.readE_spec s col hx₀ bankT

end Rows

/-! ## Lines and selected words of the bent transport -/

section Facts

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}

/-- The line expression of the transport fold is preserved along equal words. -/
theorem lineExpr_transportFoldS_congr {X X' : Word} (hX : X = X') (Q : ℕ) :
    LineExpr M (transportFoldS lo cl tr tp tin tout X Q) ↔ LineExpr M (transportFoldS lo cl tr tp tin tout X' Q) := by
  subst hX
  rfl

/-- **The nested subdivision of the bend is a line expression** around a line expression, when the transport fold
through the reversed word is one and the cups of the gates along the word are. -/
theorem lineExpr_trNestStrip : ∀ (W : Word) (Q : ℕ) {Yc : List (Fin R.letters)}
    (C : Expr R.signature [cl (innerPort tr W Q)] Yc), LineExpr M C →
    LineExpr M (transportFoldS lo cl tr tp tin tout W.reverse Q) →
    (∀ s ∈ PortNest.lettersAt tr (fun y M => (M, y)) W Q, LineExpr M (cupG s.1 s.2)) →
    LineExpr M (PortNest.nestStrip (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      (portW := fun M => [cl M]) (trGate lo cl tr tp tin tout cupG) W Q C)
  | [], _, _, _, hC, _, _ => hC
  | a :: W, Q, _, C, hC, hF, hcup => by
      have hF' : LineExpr M (transportFoldS lo cl tr tp tin tout (W.reverse ++ [a]) Q) :=
        (lineExpr_transportFoldS_congr (show (a :: W).reverse = W.reverse ++ [a] from List.reverse_cons) Q).mp hF
      obtain ⟨h1, h2⟩ := lineExpr_transportFoldS_append (tin := tin) (tout := tout) [a] Q W.reverse hF'
      have hleaf : LineExpr M (transportLeafS lo cl tr tp tin tout a Q) := h1.2.1
      obtain ⟨_, hQ, _⟩ := (lineExpr_transportLeafS (tin := tin) (tout := tout) a Q).mp hleaf
      have hca := hcup (Q, a) List.mem_cons_self
      have hda : M.isLine (lo (tr a Q) (dualLetter a)) := (LineExpr.letters hca).2 _ List.mem_cons_self
      have hgate : LineExpr M (trGate lo cl tr tp tin tout cupG a Q) := by
        refine ⟨⟨hca, ?_⟩, ⟨?_, hleaf⟩⟩
        · intro b hb
          rw [List.mem_singleton.mp hb]
          exact hQ
        · intro b hb
          rw [List.mem_singleton.mp hb]
          exact hda
      refine ⟨hgate, ⟨?_, ⟨lineExpr_trNestStrip W (tr a Q) C hC h2
        fun s hs => hcup s (List.mem_cons_of_mem _ hs), ?_⟩⟩⟩
      · intro b hb
        rw [List.mem_singleton.mp hb]
        exact hda
      · intro b hb
        rw [List.mem_singleton.mp hb]
        exact (LineExpr.letters hleaf).1 _ List.mem_cons_self

/-- **The letters of the dual word are lines** when the cups of the gates along the word are line expressions. -/
theorem isLine_foldDual (Y : Word) (N : ℕ) (hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2)) :
    ∀ x ∈ foldDual lo tr Y N, M.isLine x := by
  intro x hx
  have hx' : x ∈ (trSteps tr Y N).map (fun s => lo (tr s.2 s.1) (dualLetter s.2)) := by
    rw [trSteps, PortNest.lettersAt_map]
    exact hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx'
  exact (LineExpr.letters (hcupY s hs)).2 _ List.mem_cons_self

/-- **The bent transport is a line expression** when the transport fold is one and the cups of the gates along its
word are. -/
theorem lineExpr_trBent (Y : Word) (N : ℕ) (hlF : LineExpr M (transportFoldS lo cl tr tp tin tout Y N))
    (hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2)) :
    LineExpr M (trBent lo cl tr tp tin tout cupG Y N) := by
  have hio := LineExpr.letters hlF
  refine ⟨(lineExpr_castTarget _ _).mpr (lineExpr_trNestStrip Y.reverse N _ ?_
    ((lineExpr_transportFoldS_congr (List.reverse_reverse Y) N).mpr hlF) hcupY), (lineExpr_readsOn _).mpr ?_⟩
  · intro b hb
    rw [List.mem_singleton.mp hb, innerPort_reverse]
    exact hio.2 _ List.mem_cons_self
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact isLine_foldDual Y N hcupY b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hio.2 _ List.mem_cons_self
      · exact hio.1 _ (List.mem_append_left _ hb)

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- **The bent transport keeps the selected parts**: its reader layer absorbs its selection. -/
theorem keepsSel_trBent (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k) (Y : Word) (N : ℕ) :
    KeepsSel laws couponOut (trBent lo cl tr tp tin tout cupG Y N) :=
  keepsSel_comp_reads couponLetters _ _ (isReads_readsOn _)

/-- **The output selected word of the bent transport is the slots of its readers.** -/
theorem outSel_trBent (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k) (Y : Word) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (trBent lo cl tr tp tin tout cupG Y N)) (su : SelWord R)
    (hsu : su.letters = [cl N]) :
    outSel couponOut (trBent lo cl tr tp tin tout cupG Y N) ℓ su = outSel couponOut (readsOn _) ℓ.2.2 [] := by
  change outSel couponOut (readsOn _) ℓ.2.2 (outSel couponOut (trNestW lo cl tr tp tin tout cupG Y N) ℓ.2.1 su) = _
  have hl := congrArg List.length
    (letters_outSel couponLetters (trNestW lo cl tr tp tin tout cupG Y N) ℓ.2.1 su hsu)
  simp only [SelWord.letters, List.length_map] at hl
  rw [EvenProg.outSel_readsOn, List.drop_eq_nil_of_le (le_of_eq hl), List.append_nil]

end Facts

/-! ## The entry of the bent transport at a twist -/

section Entry

variable (tr : Letter → ℕ → ℕ)
  (P : ProbeTables M hsize Λ val) (T : EvenTables M hsize Λ val) (Rd : ReadTables P T) (A : SelAlg R)
  (gateE : Letter → ℕ → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)

/-- **The entry of the bent transport at a twist** (Lemma 14.37): the identity of the current at the twist,
then the read-off at the moved current of the letter updates from the identity of the inner current, the far, inner
and dual selections being those of the output selected word `τ`. -/
def bentE (Y : Word) (N : ℕ) (idN : R.Perms → A.Sel → Fin M.blocks → T.Entry) (τ : A.Sel) (h : R.Perms) (σ : A.Sel)
    (col : Fin M.blocks) : T.Entry :=
  T.compE (idN h σ col) (fun c' =>
    match A.den (A.move h σ) with
    | [s] => Rd.readE s c' (stripE tr P gateE idE
        (fun c₁ => match (A.den τ).drop Y.length with
          | m :: _ => idE m 1 c₁
          | [] => none) 1 Y.reverse N ((A.den τ).take Y.length) ((A.den τ).drop (Y.length + 1)).reverse 1 c')
    | _ => none)

end Entry

section EntrySpec

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}
  {P : ProbeTables M hsize Λ val} {T : EvenTables M hsize Λ val} {Rd : ReadTables P T} {A : SelAlg R}
  {gateE : Letter → ℕ → R.Perms → P.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- **The entry of the bent transport represents its full row at every twist** (Lemma 14.37): at a consistent
labelling, an input selected current and the output selected word of its readers, under the specifications of the
identity of the current, the gate entries at the letters of `Q` and the identity entries of the probe tables, the
read-off tables, the bank of the levels of the nested subdivision and the bank of the row evaluator, when the transport
fold and the cups of the gates along its word are line expressions; the letters of `Y` satisfy `Q`, at which the letter
transports are natural. -/
theorem bentE_spec_on (W : WordLines M) (ML : MultLines M hsize)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hFcup : ∀ N y, Forced R laws (cupG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (hgateE : ∀ (y : Letter), Q y → ∀ (M' : ℕ) (h : R.Perms)
      (ℓg : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG y M')),
      R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG y M') ℓg →
      P.LRepresents (gateE y M' h) ([lo (tr y M') (dualLetter y)] ++ ([cl (tr y M')] ++ [lo M' y]))
        (ML.lmat (trGate lo cl tr tp tin tout cupG y M') ℓg h))
    (hidE : ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      P.Represents (idE s t c) (ML.prow (Expr.id [s.1]) 1 t [s] rfl c))
    (hreadT : ∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c' : Fin M.blocks) (r : Fin P.n),
      InLines T.rep (M.readRow hsize [x] rfl c' (P.rep r)))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y) (hlF : LineExpr M (transportFoldS lo cl tr tp tin tout Y N))
    (hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2))
    (hSB : PortNest.StripBank (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      (portW := fun M => [cl M]) (trGate lo cl tr tp tin tout cupG) ML P Y.reverse N
      (Expr.id [cl (innerPort tr Y.reverse N)]) 1)
    {idN : R.Perms → A.Sel → Fin M.blocks → T.Entry} (hidN : IdRep A T idN W [cl N])
    (ℓ : Expr.Labels R.Perms R.readerCount (trBent lo cl tr tp tin tout cupG Y N))
    (hc : R.ConsistentNode laws (trBent lo cl tr tp tin tout cupG Y N) ℓ)
    (h : R.Perms) (σ : A.Sel) (su : SelWord R) (hσ : A.den σ = su) (eu : su.letters = [cl N])
    (τ : A.Sel) (sv : SelWord R) (hτ : A.den τ = sv)
    (ev : sv.letters = foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N))
    (hsv : sv = outSel couponOut (trBent lo cl tr tp tin tout cupG Y N) ℓ (SelWord.move h su))
    (col : Fin M.blocks) :
    T.Represents (bentE tr P T Rd A gateE idE Y N idN τ h σ col)
      (W.fullRowOf hsize (trBent lo cl tr tp tin tout cupG Y N) ℓ h su sv eu ev col) := by
  -- the input is one selected current
  obtain ⟨s, rfl⟩ : ∃ s, su = [s] := by
    have hl1 : su.length = 1 := by
      have := congrArg List.length eu
      simpa [SelWord.letters] using this
    exact List.length_eq_one_iff.mp hl1
  have hs1 : s.1 = cl N := by simpa [SelWord.letters] using eu
  -- the lines: the letters and currents of the fold, the dual letters of the cups
  have hio := LineExpr.letters hlF
  have hN : M.isLine (cl N) := hio.1 _ (List.mem_append_right _ List.mem_cons_self)
  have hYl : ∀ x ∈ foldWord lo tr Y N, M.isLine x := fun x hx => hio.1 _ (List.mem_append_left _ hx)
  have hYd : ∀ x ∈ foldDual lo tr Y N, M.isLine x := isLine_foldDual Y N hcupY
  have hlu : ∀ x ∈ ([s] : SelWord R), M.isLine x.1 := fun x hx => by
    rw [List.mem_singleton.mp hx, hs1]
    exact hN
  have hlv : ∀ x ∈ sv, M.isLine x.1 := by
    intro x hx
    have hx' : x.1 ∈ sv.letters := List.mem_map_of_mem hx
    rw [ev] at hx'
    rcases List.mem_append.mp hx' with ha | ha
    · exact hYd _ ha
    · rcases List.mem_cons.mp ha with ha | ha
      · rw [ha]
        exact hio.2 _ List.mem_cons_self
      · exact hYl _ ha
  have hks := keepsSel_trBent (laws := laws) (lo := lo) (cl := cl) (tr := tr) (tp := tp) (tin := tin) (tout := tout)
    (cupG := cupG) (couponOut := couponOut) couponLetters Y N
  have hlE := lineExpr_trBent (M := M) Y N hlF hcupY
  have bank := hbank _ ℓ h [s] sv eu ev col hc hks hlE hsv
  rw [W.fullRowOf_twist hsize _ ℓ hc hks h [s] eu sv ev hsv hlu hlv col] at bank ⊢
  unfold bentE
  refine T.compE_spec ?_ ?_ bank
  · exact hidN (fun a ha => by rw [List.mem_singleton.mp ha]; exact hN) 1 h h rfl rfl σ [s] hσ eu _ _ col rfl
  · intro c'
    have hmove : A.den (A.move h σ) = [⟨s.1, R.readerAct h s.1 s.2⟩] := by
      rw [A.den_move, hσ]
      rfl
    -- the output selected word: the far selections, the inner current, the dual selections
    have hlen : sv.length = Y.length + (1 + Y.length) := by
      have := congrArg List.length ev
      simp only [SelWord.letters, List.length_map, List.length_append, List.length_cons, length_foldDual,
        length_foldWord] at this
      omega
    obtain ⟨m, rest, hmr⟩ : ∃ m rest, sv.drop Y.length = m :: rest := by
      match hd : sv.drop Y.length with
      | m :: rest => exact ⟨m, rest, rfl⟩
      | [] =>
          have := congrArg List.length hd
          simp only [List.length_drop, List.length_nil] at this
          omega
    have hrest : sv.drop (Y.length + 1) = rest := by
      rw [← List.drop_drop, hmr]
      rfl
    have hletD : (sv.drop Y.length).map Sigma.fst = cl (trW tr Y N) :: foldWord lo tr Y N := by
      change SelWord.letters (sv.drop Y.length) = _
      rw [SelWord.letters_drop, ev, List.drop_left' (length_foldDual lo tr Y N)]
    rw [hmr] at hletD
    simp only [List.map_cons, List.cons.injEq] at hletD
    obtain ⟨hm1, hrestL⟩ := hletD
    have hfs : (sv.take Y.length).map Sigma.fst = foldDual lo tr Y N := by
      change SelWord.letters (sv.take Y.length) = _
      rw [SelWord.letters_take, ev, List.take_left' (length_foldDual lo tr Y N)]
    have hds : ((sv.drop (Y.length + 1)).reverse).map Sigma.fst = (foldWord lo tr Y N).reverse := by
      rw [hrest, List.map_reverse, hrestL]
    have eC : SelWord.letters [m] = [cl (innerPort tr Y.reverse N)] := by
      simp [SelWord.letters, hm1, innerPort_reverse]
    have hlC : ∀ x ∈ ([m] : SelWord R), M.isLine x.1 := fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact hlv m (List.mem_of_mem_drop (by rw [hmr]; exact List.mem_cons_self))
    have hsvC : sv = stripSel (sv.take Y.length) (sv.drop (Y.length + 1)).reverse [m] := by
      rw [stripSel_eq _ _ _ (by simp only [List.length_take, List.length_reverse, List.length_drop]; omega),
        List.reverse_reverse, hrest, List.singleton_append, ← hmr, List.take_append_drop]
    -- the read-off at the moved current
    have hsv0 : sv = outSel couponOut (readsOn _) ℓ.2.2 [] :=
      hsv.trans (outSel_trBent couponLetters Y N ℓ _ (by rw [SelWord.letters_move, eu]))
    have hsvR : R.Agree (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)) (R.posOf sv)
        (readsPos _ ℓ.2.2) := fun k _ => by rw [hsv0, posOf_outSel_readsOn_nil]
    simp only [hmove, hτ, hmr]
    refine readE_trBent_spec (P := P) (ML := ML) (W := W) (T := T) (Rd := Rd) Y N ℓ hc _
      (by rw [hs1]; exact hN) (by simp [SelWord.letters, hs1]) sv ev hlv hsvR c' _ ?_ hreadT
    intro ℓ₀ hc₀
    have key := stripE_trNest_spec_on (P := P) (ML := ML) (gateE := gateE) (idE := idE) hFcup natural hgateE hidE
      Y N hY hYd hYl [m] eC hlC (fun c₁ => idE m 1 c₁)
      (fun c₁ => idE_inner_rep (P := P) (ML := ML) (idE := idE) hidE _ m (by rw [hm1, innerPort_reverse]) c₁)
      hSB ℓ₀ hc₀ _ _ hfs hds 1 (fun _ => rfl) c'
    rw [← MultLines.prow_sv_congr ML _ ℓ₀ 1 hsvC c'] at key
    exact key

end EntrySpec

end SymPlGH.Evaluation.Odd.Record
