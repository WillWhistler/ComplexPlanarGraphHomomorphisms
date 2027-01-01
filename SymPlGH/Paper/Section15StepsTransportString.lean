module

public import SymPlGH.Paper.Section15StepsTransportCarried
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingPrefix
public import SymPlGH.Evaluation.Odd.Record.Whole.WholePrefixLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.75 ((T2) transport along a string): the operators of a string, `ω_e(1 ⊗ X) = 1 ⊗ ω(X)`, the partial trace

Let `T = T₁ T'` be a string of pieces with `e T₁ = T₁ k ≠ 0` (`W.trm rd e T₁ = some k`), signed coordinates
`ρ` at `e`, and the coordinates carried from `e` along `T₁` at `k` (`carriedReading`). An operator of a
string that commutes with the right action is the action `ch_T(x)` of its *vector* `x` (`WholeLifts.act`),
and its matrix at a cut is the matrix of its vector (`AtomReading.op`).

* `string_one_tensor`: **`ω_e(1 ⊗ X) = 1 ⊗ ω(X)`**: let `X = ch_{T'}(b)` be an operator of `T'` with the vector
  `b` at `k`. The vector at `e` of `1_{T₁} ⊗ X` is `u ⊗ x'` with `tp_{T₁}(x') = b` (`u` the unit of the
  algebra of `T₁`): it is a vector at `e` whose action, cut by `e`, is the identity of `T₁` beside `X`
  (`ch_T(u ⊗ x') = 1 ⊗ ch_{T'}(tp(x'))`), and its matrix at `e` is `1 ⊗ ω(X)`, where `ω(X)` is the matrix
  of `X` in the coordinates carried from `e` along `T₁`.
* `closure_left_partial_trace`: **closing the letters of `T₁` from the left is the partial trace**: for a
  vector `x` at `e` of an operator of `T`, closing it over the letters of `T₁` from the left (the counit of
  the algebra of `T₁`) gives a vector `z` at `e` of `T'`, whose transport `tp_{T₁}(z)` has, in the carried
  coordinates, the partial trace over the factors of `T₁` of the matrix of `x` (the graded partial trace,
  which is the partial trace on the even operators).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {V : VerShared R laws} {base : Fin V.pieces → Fin R.letters} {rd : R.PieceReaders base}
  {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
  (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a)

include hCh hW snake hR hrd hri hra

omit hCh hW snake hR hrd hri hra in
/-- The matrix of a vector in the carried coordinates is the matrix at `e` of its transport along the dual
direction. -/
theorem carriedReading_op {Lw : List (Fin V.pieces)} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin V.parity e)
    (k : W.Atom) (M : List (Fin V.pieces)) (b : R.OMap [] (W.wword (M.map Ch.ty))) :
    (carriedReading Ch Lw ρ k).op M b = ρ.op M (W.transportPath Ch Lw (U := []) b) := by
  exact congrArg (opOf M) (carriedReading_omega (Ch := Ch) Lw ρ k (U := []) b)

/-- **`ω_e(1 ⊗ X) = 1 ⊗ ω(X)`** (Lemma 15.75): for an operator `X = ch_{T'}(b)` of `T'` with the vector `b`
at `k`, the vector `u ⊗ x'` (`x' = τ b`, so `tp_{T₁}(x') = b`) is a vector at `e`, its action cut by `e` is
`1_{T₁} ⊗ X`, and its matrix at `e` is `1 ⊗ ω(X)`, `ω(X)` the matrix of `X` in the carried coordinates. -/
theorem string_one_tensor {Lw M : List (Fin V.pieces)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws) {b : R.OMap [] (W.wword (M.map Ch.ty))}
    (hb : W.NeutralAt k (U := []) b) :
    tpAlong Ch Lw (U := []) (W.transportPath Ch Lw (U := []) b) = b ∧
    W.NeutralAt e (U := []) (W.placeMidP Ch.ty Lw M [] (W.transportPath Ch Lw (U := []) b)) ∧
    ocut R e.1 (W.act Ch (Lw ++ M ++ []) (W.placeMidP Ch.ty Lw M [] (W.transportPath Ch Lw (U := []) b))) =
      ocut R e.1 (ocast R (by simp) (by simp)
        (otensor laws (otensor laws (readerWord laws rd Lw) (W.act Ch M b)) (readerWord laws rd []))) ∧
    ρ.op (Lw ++ M ++ []) (W.placeMidP Ch.ty Lw M [] (W.transportPath Ch Lw (U := []) b)) =
      VerificationData.midOp Lw [] M ((carriedReading Ch Lw ρ k).op M b) := by
  obtain ⟨-, -, hBack, -⟩ := transport_along_string_core hCh hW snake hR hrd hri hra hek
  obtain ⟨hτ, hinv, -⟩ := hBack (U := []) b hb
  have hpy : W.NeutralAt e (U := []) (W.placeMidP Ch.ty Lw M [] (W.transportPath Ch Lw (U := []) b)) := by
    rw [placeMidP_eq_cut hW Ch.ty Lw M [] hτ]
    exact neutralAt_otensor_states hW Ch.ty (Lw ++ M) []
      (neutralAt_otensor_states hW Ch.ty Lw M (neutralAt_cutUnit hW e (Lw.map Ch.ty)) hτ)
      (neutralAt_cutUnit hW e (([] : List (Fin V.pieces)).map Ch.ty))
  refine ⟨hinv, hpy, ?_, ?_⟩
  · exact act_gap hW hCh hrd hR hri snake (transportPath_gap hW hrd hri hR hra snake hCh) Lw M [] hek hb.1 hb.2
  · rw [AtomReading.op_placeMidP hW hρ Lw M [] hτ, carriedReading_op (Lw := Lw) ρ k M b]

/-- **Closing the letters of `T₁` from the left is the partial trace** (Lemma 15.75): for a vector `x` at
`e` of an operator of `T₁ T'`, the closure `z` of `x` over the letters of `T₁` from the left by the counit
of their algebra is a vector at `e`, and the matrix of its transport `tp_{T₁}(z)` in the coordinates
carried from `e` along `T₁` is the partial trace over the factors of `T₁` of the matrix of `x` at `e`. -/
theorem closure_left_partial_trace {T₁ T' : List (Fin V.pieces)} {e k : W.Atom} (hek : W.trm rd e T₁ = some k)
    {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws)
    {x : R.OMap [] (W.wword (([] ++ T₁ ++ T').map Ch.ty))} (hx : W.NeutralAt e (U := []) x) :
    W.NeutralAt e (U := []) (W.midTraceP Ch.ty [] T₁ T' (ocut R e.1 (W.unitWord (T₁.map Ch.ty))) x) ∧
    (carriedReading Ch T₁ ρ k).op T'
        (tpAlong Ch T₁ (U := []) (W.midTraceP Ch.ty [] T₁ T' (ocut R e.1 (W.unitWord (T₁.map Ch.ty))) x)) =
      V.mptr [] T₁ T' (ρ.op ([] ++ T₁ ++ T') x) := by
  obtain ⟨-, hBij, -⟩ := transport_along_string_core hCh hW snake hR hrd hri hra hek
  have hu := neutralAt_cutUnit hW e (T₁.map Ch.ty)
  have hz := neutralAt_midTraceP hW Ch.ty [] T₁ T' hu hx
  refine ⟨hz, ?_⟩
  refine (carriedReading_op (Lw := T₁) ρ k T' _).trans ?_
  erw [hBij _ hz]
  have h1 := AtomReading.op_midTraceP hW hρ [] T₁ T' hu hx
  have hone : ρ.op T₁ (ocut R e.1 (W.unitWord (T₁.map Ch.ty))) = 1 := by
    show opOf T₁ (ρ.omega [] T₁ (cplx (ocut R e.1 (W.unitWord (T₁.map Ch.ty))))) = 1
    rw [AtomReading.omega_unitWord hW hρ T₁, ← VerShared.opCoords_one V T₁, VerShared.opCoords_eq_opCoordsOf,
      opOf_opCoordsOf]
  have hmid : VerificationData.midOp (V := V) [] T' T₁ 1 = 1 := by
    ext i j
    simp [VerificationData.midOp, Matrix.one_apply]
  change ρ.op ([] ++ T') _ = _
  rw [h1]
  erw [hone]
  rw [hmid, one_mul]

end SymPlGH.Paper.Section15Steps
