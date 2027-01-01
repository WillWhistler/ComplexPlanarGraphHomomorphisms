module

public import SymPlGH.Even.Direct.Core.CoreWalkMapSigWith
public import SymPlGH.Even.Direct.Core.CoreWalkMapSig
public import SymPlGH.Evaluation.Odd.Record.Core.CoreReachedOutputs
public import SymPlGH.Evaluation.Odd.Record.Row.RowMapSig
/-!
# The facts of the pair test along the walk with its coupons mapped at chosen permutations

Lemmas 14.22 and 14.36, read along a map of coupon signatures keeping the words of the
coupons (as the embedding of a datum into the datum with mirrors).

The walk with its coupons mapped at the permutations `i`, `o` agreeing with those of the walk on the mapped expressions
(`CoreWalk.mapSigWith`) reaches from a mapped root exactly the mapped visits (`CoreReached.mapSigWith`,
`CoreReached.of_mapSigWith`), with the entries, supports, top labels and direction labels of the walk there
(`CoreEval.mapSigWith_eval`, `CoreVisit.mapSigWith_entryNZ_eq`, `CoreVisit.mapSigWith_topOf`, `dirLabel_mapSigWith`), as
the walk with the coupons mapped does. So the facts of the pair test at the enlarged ports pass from the one to the
other (`CoreNative.mapSig_of_mapSigWith`). At the route `i`, `o` are the permutations of the input and output words of
the expressions with mirrors, which are those of their expansions at every expression.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)

section Evals

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)}

variable (Ev : CoreEval Wk M hsize Λ val) {f} (hf : Function.Injective f)
  (hout : ∀ k, S'.output (f k) = S.output k) {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c)
  (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)

variable [Group H]

include hf hout hi ho in
/-- Mapping at chosen permutations does not change the evaluation. -/
theorem CoreEval.mapSigWith_eval (z : Fin N → Fin q) (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (h : R.Perms) (s : H) (sv : (Wk.AL z).Sel) (col : Fin M.blocks) :
    (Ev.mapSigWith (f := f) i o).eval z (CExpr.mapSig f c) y off ρ h s sv col = Ev.eval z c y off ρ h s sv col :=
  evalPL_mapSig f Wk.code Wk.act hi ho Wk.ws (Wk.AL z) Ev.P
    (pushSig_mapSig f hf Ev.isLocal) (pushSig_mapSig f hf Ev.isStripP) (pushSig_mapSig f hf (Ev.LH z))
    (fun a b c e => by
      simp only [CoreEval.mapSigWith, CoreEval.mapSig]
      rw [pushSig_mapSig f hf, pushSig_mapSig f hf, pushSig_mapSig f hf]
      exact pushSig_mapSig f hf (fun e₀ => Ev.SH z a b c e₀) e)
    (pushSig_mapSig f hf (Ev.PH z)) hout c y off ρ h s sv col

include hf hout hi ho in
/-- Mapping visits at chosen permutations does not change the nonzero test of their entries. -/
theorem CoreVisit.mapSigWith_entryNZ_eq (ok : H → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop)
    (v : CoreVisit.Of Wk) (col : Fin M.blocks) :
    CoreVisit.entryNZ (Wk.mapSigWith f i o) (Ev.mapSigWith (f := f) i o) ok D (CoreVisit.mapSigWith f Wk i o v) col =
      CoreVisit.entryNZ Wk Ev ok D v col := by
  funext z
  unfold CoreVisit.entryNZ CoreVisit.entryOf
  exact congrArg (fun x => ok v.row.ρ col ∧ D z ∧ ∃ g r, x = some (some (g, r)))
    (Ev.mapSigWith_eval hf hout hi ho z v.row.node (v.row.y z) v.row.off v.row.ρ (v.tw z) v.s (v.sv z) col)

end Evals

section Reached

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {f}
  (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  (leafL : ℕ → Bool) {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c)
  (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)

include hf hin hout hc hi ho in
/-- Reached visits map to reached visits at chosen permutations. -/
theorem CoreReached.mapSigWith {u₀ v : CoreVisit.Of Wk} (h : CoreReached Wk leafL carries u₀ v) :
    CoreReached (Wk.mapSigWith f i o) leafL carries' (CoreVisit.mapSigWith f Wk i o u₀)
      (CoreVisit.mapSigWith f Wk i o v) :=
  walkVisits_mapSig f hc leafL (node := fun v : CoreVisit.Of Wk => v.row.node)
    (node' := fun v : CoreVisit.Of (Wk.mapSigWith f i o) => v.row.node) (φ := CoreVisit.mapSigWith f Wk i o)
    (fun _ => rfl) (CoreVisit.mapSigWith_armCL Wk) (CoreVisit.mapSigWith_armCR Wk hf hin hi ho)
    (CoreVisit.mapSigWith_armTL Wk hin hout hi ho) (fun v a b => CoreVisit.mapSigWith_armTR Wk v a b hin hout) h

include hf hin hout hc hi ho in
/-- A visit reached from a visit mapped at chosen permutations is a mapped reached visit. -/
theorem CoreReached.of_mapSigWith {u₀ : CoreVisit.Of Wk} {w : CoreVisit.Of (Wk.mapSigWith f i o)}
    (h : CoreReached (Wk.mapSigWith f i o) leafL carries' (CoreVisit.mapSigWith f Wk i o u₀) w) :
    ∃ v, w = CoreVisit.mapSigWith f Wk i o v ∧ CoreReached Wk leafL carries u₀ v :=
  walkVisits_of_mapSig f hc leafL (node := fun v : CoreVisit.Of Wk => v.row.node)
    (node' := fun v : CoreVisit.Of (Wk.mapSigWith f i o) => v.row.node) (φ := CoreVisit.mapSigWith f Wk i o)
    (fun _ => rfl) (CoreVisit.mapSigWith_armCL Wk) (CoreVisit.mapSigWith_armCR Wk hf hin hi ho)
    (CoreVisit.mapSigWith_armTL Wk hin hout hi ho) (fun v a b => CoreVisit.mapSigWith_armTR Wk v a b hin hout) h

include hi ho in
/-- Mapping visits at chosen permutations does not change their top. -/
theorem CoreVisit.mapSigWith_topOf (v : CoreVisit.Of Wk) (z : Fin N → Fin q) :
    CoreVisit.topOf (Wk.mapSigWith f i o) (CoreVisit.mapSigWith f Wk i o v) z = CoreVisit.topOf Wk v z :=
  topCL_mapSig f Wk.code Wk.act hi ho v.row.node _ _

end Reached

section Native

open SymPlGH.Core (LabelCongruence)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val) {f}
  (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c) (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)
  {ok : H → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool}
  {op : Fin q → Fin q → Fin q → Fin q} {nC : ℕ} {cls : H → Fin M.blocks → Option (Fin nC)}

include hf hout hi ho in
/-- Mapping visits at chosen permutations does not change their direction labels. -/
theorem dirLabel_mapSigWith (v : CoreVisit.Of Wk) (col : Fin M.blocks) (z : Fin N → Fin q) :
    dirLabel (Wk.mapSigWith f i o) (Ev.mapSigWith (f := f) i o) (CoreVisit.mapSigWith f Wk i o v) col z =
      dirLabel Wk Ev v col z := by
  unfold dirLabel
  rw [show CoreVisit.entryOf (Wk.mapSigWith f i o) (Ev.mapSigWith (f := f) i o) (CoreVisit.mapSigWith f Wk i o v) z
    col = CoreVisit.entryOf Wk Ev v z col from Ev.mapSigWith_eval hf hout hi ho z v.row.node _ _ _ _ _ _ _,
    CoreVisit.mapSigWith_topOf hi ho]
  rcases CoreVisit.entryOf Wk Ev v z col with _ | _ | ⟨_, _⟩ <;> rfl

include hf hin hout hc hi ho in
/-- **The facts of the pair test at the enlarged ports pass from the walk at the permutations `i`, `o` to the walk with
the coupons mapped**, with column maps and diagonals agreeing at the mapped visits: both walks have the visits of the
walk mapped, with its entries, supports, top labels and direction labels. -/
theorem CoreNative.mapSig_of_mapSigWith {u₀ : CoreVisit.Of Wk}
    {colMap : CoreVisit.Of (Wk.mapSig f) → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg : CoreVisit.Of (Wk.mapSig f) → (Fin N → Fin q) → Prop}
    {colMap' : CoreVisit.Of (Wk.mapSigWith f i o) → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg' : CoreVisit.Of (Wk.mapSigWith f i o) → (Fin N → Fin q) → Prop}
    (hcol : ∀ v, colMap (CoreVisit.mapSig f Wk v) = colMap' (CoreVisit.mapSigWith f Wk i o v))
    (hdg : ∀ v, dg (CoreVisit.mapSig f Wk v) = dg' (CoreVisit.mapSigWith f Wk i o v))
    (Hn : CoreNative (Wk.mapSigWith f i o) (Ev.mapSigWith (f := f) i o) ok D localL stripL leafL carries' op cls colMap'
      dg' (CoreVisit.mapSigWith f Wk i o u₀)) :
    CoreNative (Wk.mapSig f) (Ev.mapSig f) ok D localL stripL leafL carries' op cls colMap dg
      (CoreVisit.mapSig f Wk u₀) where
  closed w hw col := by
    obtain ⟨v, rfl, hv⟩ := CoreReached.of_mapSig hf hin hout hc leafL hw.1
    rw [CoreVisit.mapSig_entryNZ_eq hf hout, ← CoreVisit.mapSigWith_entryNZ_eq Ev hf hout hi ho]
    exact Hn.closed _ ⟨CoreReached.mapSigWith hf hin hout hc leafL hi ho hv, hw.2⟩ col
  congruent w hw col := by
    obtain ⟨v, rfl, hv⟩ := CoreReached.of_mapSig hf hin hout hc leafL hw.1
    rw [CoreVisit.mapSig_entryNZ_eq hf hout, ← CoreVisit.mapSigWith_entryNZ_eq Ev hf hout hi ho]
    have e : dirLabel (Wk.mapSig f) (Ev.mapSig f) (CoreVisit.mapSig f Wk v) col =
        dirLabel (Wk.mapSigWith f i o) (Ev.mapSigWith (f := f) i o) (CoreVisit.mapSigWith f Wk i o v) col :=
      funext fun z => (dirLabel_mapSig Ev hf hout v col z).trans (dirLabel_mapSigWith Ev hf hout hi ho v col z).symm
    rw [e]
    exact Hn.congruent _ ⟨CoreReached.mapSigWith hf hin hout hc leafL hi ho hv, hw.2⟩ col
  classConst w hw b b' hb hs := by
    obtain ⟨v, rfl, hv⟩ := CoreReached.of_mapSig hf hin hout hc leafL hw.1
    rw [CoreVisit.mapSig_entryNZ_eq hf hout, CoreVisit.mapSig_entryNZ_eq hf hout,
      ← CoreVisit.mapSigWith_entryNZ_eq Ev hf hout hi ho, ← CoreVisit.mapSigWith_entryNZ_eq Ev hf hout hi ho]
    exact Hn.classConst _ ⟨CoreReached.mapSigWith hf hin hout hc leafL hi ho hv, hw.2⟩ b b' hb hs
  childKind w hw hk := by
    obtain ⟨v, rfl, hv⟩ := CoreReached.of_mapSig hf hin hout hc leafL hw
    have h := Hn.childKind _ (CoreReached.mapSigWith hf hin hout hc leafL hi ho hv) hk
    rw [CoreVisit.mapSigWith_stripChild Wk hin hout hi ho] at h
    rw [CoreVisit.mapSig_stripChild hf hin hout]
    exact h
  strip w a b hw hn hk col z := by
    obtain ⟨v, rfl, hv⟩ := CoreReached.of_mapSig hf hin hout hc leafL hw
    obtain ⟨a₀, b₀, hn₀, rfl, rfl⟩ := CExpr.mapSig_eq_comp f hn
    have h := Hn.strip _ _ _ (CoreReached.mapSigWith hf hin hout hc leafL hi ho hv) hn hk col z
    rw [CoreVisit.mapSigWith_armCR Wk hf hin hi ho, CoreVisit.mapSigWith_stripChild Wk hin hout hi ho] at h
    simp only [CoreVisit.mapSigWith_entryNZ_eq Ev hf hout hi ho, ← hcol, ← hdg] at h
    rw [CoreVisit.mapSig_armCR Wk hf hin, CoreVisit.mapSig_stripChild hf hin hout]
    simp only [CoreVisit.mapSig_entryNZ_eq hf hout]
    exact h

end Native

section Transfer

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {f}
  (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  {leafL : ℕ → Bool} {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c)
  (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)

include hf hin hout hc hi ho in
/-- **A visit reached in the walk at the permutations `i`, `o` from a mapped visit is reached in the walk with the
coupons mapped**: both reach the mapped visits reached by the walk. -/
theorem CoreReached.mapSig_of_mapSigWith {u₀ : CoreVisit.Of Wk} {w : CoreVisit.Of (Wk.mapSigWith f i o)}
    (h : CoreReached (Wk.mapSigWith f i o) leafL carries' (CoreVisit.mapSigWith f Wk i o u₀) w) :
    CoreReached (Wk.mapSig f) leafL carries' (CoreVisit.mapSig f Wk u₀) w := by
  obtain ⟨v, rfl, hv⟩ := CoreReached.of_mapSigWith hf hin hout hc leafL hi ho h
  exact CoreReached.mapSig hf hin hout hc leafL hv

include hf hin hout hc hi ho in
/-- **A visit reached in the walk with the coupons mapped from a mapped visit is reached in the walk at the
permutations `i`, `o`.** -/
theorem CoreReached.mapSigWith_of_mapSig {u₀ : CoreVisit.Of Wk} {w : CoreVisit.Of (Wk.mapSig f)}
    (h : CoreReached (Wk.mapSig f) leafL carries' (CoreVisit.mapSig f Wk u₀) w) :
    CoreReached (Wk.mapSigWith f i o) leafL carries' (CoreVisit.mapSigWith f Wk i o u₀) w := by
  obtain ⟨v, rfl, hv⟩ := CoreReached.of_mapSig hf hin hout hc leafL h
  exact CoreReached.mapSigWith hf hin hout hc leafL hi ho hv

include hf hin hout hc hi ho in
/-- Reachability for the walk mapped at chosen permutations gives reachability for the plainly
mapped walk. -/
theorem CoreReachedE.mapSig_of_mapSigWith {localL stripL : ℕ → Bool} {u₀ : CoreVisit.Of Wk}
    {w : CoreVisit.Of (Wk.mapSigWith f i o)}
    (h : CoreReachedE (Wk.mapSigWith f i o) localL stripL leafL carries' (CoreVisit.mapSigWith f Wk i o u₀) w) :
    CoreReachedE (Wk.mapSig f) localL stripL leafL carries' (CoreVisit.mapSig f Wk u₀) w :=
  ⟨CoreReached.mapSig_of_mapSigWith hf hin hout hc hi ho h.1, h.2⟩

include hf hin hout hc hi ho in
/-- Reachability for the plainly mapped walk gives reachability for the walk mapped at chosen
permutations. -/
theorem CoreReachedE.mapSigWith_of_mapSig {localL stripL : ℕ → Bool} {u₀ : CoreVisit.Of Wk}
    {w : CoreVisit.Of (Wk.mapSig f)}
    (h : CoreReachedE (Wk.mapSig f) localL stripL leafL carries' (CoreVisit.mapSig f Wk u₀) w) :
    CoreReachedE (Wk.mapSigWith f i o) localL stripL leafL carries' (CoreVisit.mapSigWith f Wk i o u₀) w :=
  ⟨CoreReached.mapSigWith_of_mapSig hf hin hout hc hi ho h.1, h.2⟩

include hf hin hi ho in
/-- **The output of the row of a mapped visit is the same in both walks with the coupons mapped.** -/
theorem CoreVisit.outSel_mapSigWith (v : CoreVisit.Of Wk) (z : Fin N → Fin q) :
    (CoreVisit.mapSigWith f Wk i o v).row.outSel readers (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act
        (Wk.mapSigWith f i o).inProgram (Wk.mapSigWith f i o).outP (Wk.mapSigWith f i o).ws (Wk.mapSigWith f i o).AL
        (Wk.mapSigWith f i o).HoutL z =
      v.row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z := by
  show (Wk.AL z).den (outOL Wk.code Wk.act i o Wk.ws (Wk.AL z) (pushSig f (Wk.HoutL z)) (CExpr.mapSig f v.row.node)
    (v.row.y z) v.row.off v.row.ρ ((Wk.AL z).move 1 (permLift (i (CExpr.mapSig f v.row.node)) v.row.ρ) (v.row.σ z))) = _
  rw [hi, outOL_mapSig f Wk.code Wk.act hi ho Wk.ws (Wk.AL z) (pushSig_mapSig f hf (Wk.HoutL z)) hin]
  rfl

include hf hin hi ho in
/-- **A mapped visit reads its row in the walk at the permutations `i`, `o` exactly when the visit does.** -/
theorem CoreVisit.outAt_mapSigWith (D : (Fin N → Fin q) → Prop) (v : CoreVisit.Of Wk) :
    CoreVisit.OutAt (Wk.mapSigWith f i o) D (CoreVisit.mapSigWith f Wk i o v) ↔ CoreVisit.OutAt Wk D v := by
  constructor
  · intro h z hz
    exact (h z hz).trans (CoreVisit.outSel_mapSigWith hf hin hi ho v z)
  · intro h z hz
    exact (h z hz).trans (CoreVisit.outSel_mapSigWith hf hin hi ho v z).symm

include hf hin hout hc hi ho in
/-- **Every visit of the walk at the permutations `i`, `o` whose kind is not `none` reads its row** when the core reads
its row (as `coreReached_outAt_mapSig`), when the moves by `1` keep the inputs of the core, of its first arm and of the
visits reached on the domain. -/
theorem coreReached_outAt_mapSigWith {D : (Fin N → Fin q) → Prop} {v : CoreVisit.Of Wk} {cl U : CExpr S}
    (hmove1 : ∀ w, (w = v ∨ w = CoreVisit.armCL Wk v cl U ∨ CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w)
      → ∀ z, D z → (Wk.AL z).move 1 (permLift (Wk.inProgram w.row.node) w.row.ρ) (w.row.σ z) = w.row.σ z)
    (hact1 : ∀ t, Wk.act t 1 = 1) (hv : CoreVisit.OutAt Wk D v) (hn : v.row.node = .comp cl U)
    (hfirst : ∀ w f₁ g₁, CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w → w.row.node = .comp f₁ g₁ →
      isLeafC leafL (.comp f₁ g₁) = false → ∃ l s t, f₁ = .table l s t ∧ leafL l = false)
    (hlen : ∀ w f₁ g₁, CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w → w.row.node = .tensor f₁ g₁ →
      ∀ z, D z → ((CoreVisit.armTL Wk w f₁ g₁).row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL
        z).length = outLenC Wk.ws f₁)
    {localL stripL : ℕ → Bool} {w : CoreVisit.Of (Wk.mapSigWith f i o)}
    (hw : CoreReached (Wk.mapSigWith f i o) leafL carries' (CoreVisit.armCR (Wk.mapSigWith f i o)
      (CoreVisit.mapSigWith f Wk i o v) (CExpr.mapSig f cl) (CExpr.mapSig f U)) w)
    (hk : coreKind localL stripL leafL w.row.node ≠ .none) : CoreVisit.OutAt (Wk.mapSigWith f i o) D w := by
  rw [CoreVisit.mapSigWith_armCR Wk hf hin hi ho] at hw
  obtain ⟨w', rfl, hw'⟩ := CoreReached.of_mapSigWith hf hin hout hc leafL hi ho hw
  have hk' : coreKind localL stripL leafL w'.row.node ≠ .none := by
    have h := hk
    rwa [show (CoreVisit.mapSigWith f Wk i o w').row.node = CExpr.mapSig f w'.row.node from rfl,
      coreKind_mapSig] at h
  exact (CoreVisit.outAt_mapSigWith hf hin hi ho D w').mpr
    (coreReached_outAt_of_kind (fun w hw => hmove1 w (Or.inr (Or.inr hw))) hact1
      (CoreVisit.outAt_armCR hv hn (hmove1 v (Or.inl rfl)) (hmove1 _ (Or.inr (Or.inl rfl)))
        (hmove1 _ (Or.inr (Or.inr WalkVisits.root)))) hfirst hlen hw' hk')

end Transfer

end SymPlGH.Evaluation.Odd.Record
