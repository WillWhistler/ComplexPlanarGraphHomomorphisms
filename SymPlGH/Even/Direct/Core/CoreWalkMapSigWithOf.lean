module

public import SymPlGH.Even.Direct.Core.CoreWalkMapSigWithNative
public import SymPlGH.Even.Direct.Core.CoreVisitPush

/-!
# The native facts and word tables of a core from the walk with its coupons mapped at chosen permutations

Lemmas 14.36 and 14.37, read along a map of coupon signatures keeping the words of the coupons.

The walk with its coupons mapped at permutations `i`, `o` agreeing with those of the walk on the mapped expressions
(`CoreWalk.mapSigWith`) has the mapped visits of the walk, with their entries, supports, direction labels, arms and
children (`CoreReached.mapSigWith`, `CoreReachedAt.mapSigWith`, `CoreVisit.mapSigWith_entryNZ_eq`,
`dirLabel_mapSigWith`, `CoreVisit.mapSigWith_armCR`, `CoreVisit.mapSigWith_stripChild`). So the facts of the pair test
at the enlarged ports and the word tables at the nodes of a core pass from it to the walk
(`CoreNative.of_mapSigWith`, `CoreSegWordTables.of_mapSigWith`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)

section NativeW

open SymPlGH.Core (LabelCongruence)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val} {f}
  (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c) (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  {ok : H → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool}
  {op : Fin q → Fin q → Fin q → Fin q} {nC : ℕ} {cls : H → Fin M.blocks → Option (Fin nC)}

include hf hin hout hc hi ho in
/-- **The facts of the pair test at the enlarged ports pass from the walk with the coupons mapped at the permutations
  `i`, `o`**, with the column
map and the diagonal read at the mapped visits. -/
theorem CoreNative.of_mapSigWith {u₀ : CoreVisit.Of Wk}
    {colMap : CoreVisit.Of (Wk.mapSigWith f i o) → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg : CoreVisit.Of (Wk.mapSigWith f i o) → (Fin N → Fin q) → Prop}
    (Hn : CoreNative (Wk.mapSigWith f i o) (Ev.mapSigWith (f := f) i o) ok D localL stripL leafL carries' op cls colMap
      dg
      (CoreVisit.mapSigWith f Wk i o u₀)) :
    CoreNative Wk Ev ok D localL stripL leafL carries op cls (fun v => colMap (CoreVisit.mapSigWith f Wk i o v))
      (fun v => dg (CoreVisit.mapSigWith f Wk i o v)) u₀ where
  closed v hv col := by
    rw [← CoreVisit.mapSigWith_entryNZ_eq Ev hf hout hi ho ok D]
    exact Hn.closed _ ⟨CoreReached.mapSigWith hf hin hout hc leafL hi ho hv.1,
      (coreEntryKind_mapSig (f := f) localL stripL leafL v.row.node).2 hv.2⟩ col
  congruent v hv col := by
    rw [← CoreVisit.mapSigWith_entryNZ_eq Ev hf hout hi ho ok D]
    have e : dirLabel Wk Ev v col = dirLabel (Wk.mapSigWith f i o) (Ev.mapSigWith (f := f) i o) (CoreVisit.mapSigWith f
      Wk i o v) col :=
      funext fun z => (dirLabel_mapSigWith Ev hf hout hi ho v col z).symm
    rw [e]
    exact Hn.congruent _ ⟨CoreReached.mapSigWith hf hin hout hc leafL hi ho hv.1,
      (coreEntryKind_mapSig (f := f) localL stripL leafL v.row.node).2 hv.2⟩ col
  classConst v hv b b' hb hs := by
    rw [← CoreVisit.mapSigWith_entryNZ_eq Ev hf hout hi ho ok D, ← CoreVisit.mapSigWith_entryNZ_eq Ev hf hout hi ho ok
      D]
    exact Hn.classConst _ ⟨CoreReached.mapSigWith hf hin hout hc leafL hi ho hv.1,
      (coreEntryKind_mapSig (f := f) localL stripL leafL v.row.node).2 hv.2⟩ b b' hb hs
  childKind v hv hk := by
    have hk' : coreKind localL stripL leafL (CoreVisit.mapSigWith f Wk i o v).row.node = .outer ∨
        coreKind localL stripL leafL (CoreVisit.mapSigWith f Wk i o v).row.node = .inner := by
      show coreKind localL stripL leafL (CExpr.mapSig f v.row.node) = .outer ∨
        coreKind localL stripL leafL (CExpr.mapSig f v.row.node) = .inner
      rw [coreKind_mapSig f localL stripL leafL v.row.node]
      exact hk
    have h := Hn.childKind _ (CoreReached.mapSigWith hf hin hout hc leafL hi ho hv) hk'
    rw [CoreVisit.mapSigWith_stripChild Wk hin hout hi ho] at h
    exact (coreEntryKind_mapSig (f := f) localL stripL leafL (CoreVisit.stripChild Wk v).row.node).1 h
  strip v a b hv hn hk col z := by
    have hn' : (CoreVisit.mapSigWith f Wk i o v).row.node = .comp (CExpr.mapSig f a) (CExpr.mapSig f b) := by
      show CExpr.mapSig f v.row.node = _
      rw [hn]; rfl
    have hk' : coreKind localL stripL leafL (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) = .strip := by
      have e := coreKind_mapSig f localL stripL leafL (.comp a b)
      simp only [CExpr.mapSig] at e
      rw [e]; exact hk
    have h := Hn.strip _ _ _ (CoreReached.mapSigWith hf hin hout hc leafL hi ho hv) hn' hk' col z
    rw [CoreVisit.mapSigWith_armCR Wk hf hin hi ho, CoreVisit.mapSigWith_stripChild Wk hin hout hi ho] at h
    rw [← CoreVisit.mapSigWith_entryNZ_eq Ev hf hout hi ho ok D v, h]
    simp only [CoreVisit.mapSigWith_entryNZ_eq Ev hf hout hi ho ok D]


include hf hin hout hc hi ho in
/-- **The word tables at the nodes of a core pass from the walk with the coupons mapped at the permutations `i`, `o`**,
  with the output classes,
the indices, the column map and the diagonal read at the mapped visits and nodes. -/
theorem CoreSegWordTables.of_mapSigWith {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    {oc : CoreVisit.Of (Wk.mapSigWith f i o) → Fin M.blocks → Fin nC → (Fin N → Fin q) → Prop}
    {rel : ℕ → (Fin N → Fin q) → Prop} {Lb : ℕ}
    {idIdx wtIdx : CExpr S' → ℕ → H → H → Fin M.blocks → Fin nC → ℕ} {repB : Fin nC → Fin M.blocks}
    {colMap : CoreVisit.Of (Wk.mapSigWith f i o) → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg : CoreVisit.Of (Wk.mapSigWith f i o) → (Fin N → Fin q) → Prop}
    (HW : CoreSegWordTables (Wk.mapSigWith f i o) (Ev.mapSigWith (f := f) i o) ok D localL stripL leafL nC carries' oc
      rel Lb idIdx wtIdx
      repB cls colMap dg (coreAtMapSigWith f i o p₀)) :
    CoreSegWordTables Wk Ev ok D localL stripL leafL nC carries (fun w => oc (CoreVisit.mapSigWith f Wk i o w)) rel Lb
      (fun c => idIdx (CExpr.mapSig f c)) (fun c => wtIdx (CExpr.mapSig f c)) repB cls
      (fun w => colMap (CoreVisit.mapSigWith f Wk i o w)) (fun w => dg (CoreVisit.mapSigWith f Wk i o w)) p₀ where
  identLt c off ρ s col K hk := HW.identLt _ off ρ s col K (by rw [coreKind_mapSig]; exact hk)
  identO w tv st hR hk col K z :=
    HW.identO _ tv st (CoreReachedAt.mapSigWith Ev hf hin hout hc leafL hi ho nC hR)
      (by show coreKind _ _ _ (CExpr.mapSig f w.row.node) = _; rw [coreKind_mapSig]; exact hk) col K z
  stripLt c off ρ s col K hk := HW.stripLt _ off ρ s col K (by rw [coreKind_mapSig]; exact hk)
  hwt w tv st a b hR hn hk col K z hok := by
    have hn' : (CoreVisit.mapSigWith f Wk i o w).row.node = .comp (CExpr.mapSig f a) (CExpr.mapSig f b) := by
      show CExpr.mapSig f w.row.node = _
      rw [hn]; rfl
    have hk' : coreKind localL stripL leafL (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) = .strip := by
      have e := coreKind_mapSig f localL stripL leafL (.comp a b)
      simp only [CExpr.mapSig] at e
      rw [e]; exact hk
    have h := HW.hwt _ tv st _ _ (CoreReachedAt.mapSigWith Ev hf hin hout hc leafL hi ho nC hR) hn' hk' col K z hok
    rw [CoreVisit.mapSigWith_armCR Wk hf hin hi ho, CoreVisit.mapSigWith_stripChild Wk hin hout hi ho] at h
    exact h
  hwt0 w tv st a b hR hn hk col K z hrel := by
    have hn' : (CoreVisit.mapSigWith f Wk i o w).row.node = .comp (CExpr.mapSig f a) (CExpr.mapSig f b) := by
      show CExpr.mapSig f w.row.node = _
      rw [hn]; rfl
    have hk' : coreKind localL stripL leafL (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) = .strip := by
      have e := coreKind_mapSig f localL stripL leafL (.comp a b)
      simp only [CExpr.mapSig] at e
      rw [e]; exact hk
    exact HW.hwt0 _ tv st _ _ (CoreReachedAt.mapSigWith Ev hf hin hout hc leafL hi ho nC hR) hn' hk' col K z hrel
  hcov w tv st a b hR hn hk col z b' hz hok hcm := by
    have hn' : (CoreVisit.mapSigWith f Wk i o w).row.node = .comp (CExpr.mapSig f a) (CExpr.mapSig f b) := by
      show CExpr.mapSig f w.row.node = _
      rw [hn]; rfl
    have hk' : coreKind localL stripL leafL (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) = .strip := by
      have e := coreKind_mapSig f localL stripL leafL (.comp a b)
      simp only [CExpr.mapSig] at e
      rw [e]; exact hk
    have h := HW.hcov _ tv st _ _ (CoreReachedAt.mapSigWith Ev hf hin hout hc leafL hi ho nC hR) hn' hk' col z b' hz hok
      hcm
    rw [CoreVisit.mapSigWith_armCR Wk hf hin hi ho, CoreVisit.mapSigWith_stripChild Wk hin hout hi ho] at h
    exact h
  hrep w tv st a b hR hn hk b' K hcl := by
    have hn' : (CoreVisit.mapSigWith f Wk i o w).row.node = .comp (CExpr.mapSig f a) (CExpr.mapSig f b) := by
      show CExpr.mapSig f w.row.node = _
      rw [hn]; rfl
    have hk' : coreKind localL stripL leafL (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) = .strip := by
      have e := coreKind_mapSig f localL stripL leafL (.comp a b)
      simp only [CExpr.mapSig] at e
      rw [e]; exact hk
    have h := HW.hrep _ tv st _ _ (CoreReachedAt.mapSigWith Ev hf hin hout hc leafL hi ho nC hR) hn' hk' b' K
    rw [CoreVisit.mapSigWith_armCR Wk hf hin hi ho, CoreVisit.mapSigWith_stripChild Wk hin hout hi ho] at h
    exact h hcl

end NativeW

section ReachedW

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val) {f}
  (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  (leafL : ℕ → Bool) {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c)
  (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)

include hf hin hout hc hi ho in
/-- **The visits with their places reached from a mapped root in the walk at the permutations `i`, `o` are the maps of
the visits with their places reached.** -/
theorem CoreReachedAt.of_mapSigWith (nC : ℕ) {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    {w : CoreVisit.Of (Wk.mapSigWith f i o) × ℕ × ℕ}
    (h : CoreReachedAt (Wk.mapSigWith f i o) (Ev.mapSigWith i o) leafL nC carries' (coreAtMapSigWith f i o p₀) w) :
    ∃ p, w = coreAtMapSigWith f i o p ∧ CoreReachedAt Wk Ev leafL nC carries p₀ p :=
  walkVisits_of_mapSig f hc leafL (node := fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
    (node' := fun p : CoreVisit.Of (Wk.mapSigWith f i o) × ℕ × ℕ => p.1.row.node) (φ := coreAtMapSigWith f i o)
    (fun _ => rfl)
    (fun p a b => by simp only [coreAtMapSigWith, CoreVisit.atCL, CoreVisit.mapSigWith_armCL Wk])
    (fun p a b => by
      simp only [coreAtMapSigWith, CoreVisit.atCR, CoreVisit.mapSigWith_armCR Wk hf hin hi ho, length_tokens_mapSig,
        evalVisits_mapSig f hc leafL]
      rfl)
    (fun p a b => by simp only [coreAtMapSigWith, CoreVisit.atTL, CoreVisit.mapSigWith_armTL Wk hin hout hi ho])
    (fun p a b => by
      simp only [coreAtMapSigWith, CoreVisit.atTR, CoreVisit.mapSigWith_armTR Wk _ a b hin hout, length_tokens_mapSig,
        evalVisits_mapSig f hc leafL]
      rfl) h

end ReachedW

section Rows

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (Wk : CoreWalk R S H d mv Z) {f : Fin S.coupons → Fin S'.coupons}

/-- **A node of the text with its expression mapped.** -/
def RowVisit.mapNode (f : Fin S.coupons → Fin S'.coupons) {Sel : Z → Type} (v : RowVisit S H Z Sel d) :
    RowVisit S' H Z Sel d :=
  ⟨CExpr.mapSig f v.node, v.off, v.ρ, v.y, v.σ⟩

variable (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k) {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c)
  (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)

include hf hin hout hi ho in
/-- **The nodes of the text reached from a root, with their expressions mapped, are reached in the walk with the
coupons mapped at the permutations `i`, `o`**, when the tests of the leaves of the walk and the carrying of the coupons
are read along the map. -/
theorem RowVisits.mapSigWith {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool}
    (hc : ∀ k, carries' (f k) = carries k) {island : CExpr S → Bool} {island' : CExpr S' → Bool}
    (hisl : ∀ c, island' (CExpr.mapSig f c) = island c) {v₀ v : RowVisit S H Z (fun z => (Wk.AL z).Sel) d}
    (h : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ v) :
    RowVisits (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act (Wk.mapSigWith f i o).inProgram
      (Wk.mapSigWith f i o).outP (Wk.mapSigWith f i o).ws (Wk.mapSigWith f i o).AL (Wk.mapSigWith f i o).HoutL
      carries' island' (v₀.mapNode f) (v.mapNode f) := by
  have hnot : ∀ a b : CExpr S, (island (.comp a b) || occReadNode carries a b) = false →
      (island' (.comp (CExpr.mapSig f a) (CExpr.mapSig f b)) ||
        occReadNode carries' (CExpr.mapSig f a) (CExpr.mapSig f b)) = false := by
    intro a b hab
    rw [show CExpr.comp (CExpr.mapSig f a) (CExpr.mapSig f b) = CExpr.mapSig f (.comp a b) from rfl, hisl,
      occReadNode_mapSig f hc]
    exact hab
  induction h with
  | root => exact RowVisits.root
  | @compL v a b _ hn hab ih =>
      have e : (v.compL Wk.AL a).mapNode f = (v.mapNode f).compL (Wk.mapSigWith f i o).AL (CExpr.mapSig f a) :=
        (congrArg CoreVisit.row (CoreVisit.mapSigWith_armCL Wk (⟨v, 1, fun _ => 1, v.σ⟩ : CoreVisit.Of Wk) a b)).symm
      rw [e]
      exact RowVisits.compL ih (show CExpr.mapSig f v.node = _ by rw [hn]; rfl) (hnot a b hab)
  | @compR v a b _ hn hab ih =>
      have e : (v.compR Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL a b).mapNode f =
          (v.mapNode f).compR (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act (Wk.mapSigWith f i o).inProgram
            (Wk.mapSigWith f i o).outP (Wk.mapSigWith f i o).ws (Wk.mapSigWith f i o).AL (Wk.mapSigWith f i o).HoutL
            (CExpr.mapSig f a) (CExpr.mapSig f b) :=
        (congrArg CoreVisit.row
          (CoreVisit.mapSigWith_armCR Wk hf hin hi ho (⟨v, 1, fun _ => 1, v.σ⟩ : CoreVisit.Of Wk) a b)).symm
      rw [e]
      exact RowVisits.compR ih (show CExpr.mapSig f v.node = _ by rw [hn]; rfl) (hnot a b hab)
  | @tensorL v a b _ hn ih =>
      have e : (v.tensorL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL a b).mapNode f =
          (v.mapNode f).tensorL (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act (Wk.mapSigWith f i o).inProgram
            (Wk.mapSigWith f i o).outP (Wk.mapSigWith f i o).ws (Wk.mapSigWith f i o).AL (CExpr.mapSig f a)
            (CExpr.mapSig f b) :=
        (congrArg CoreVisit.row
          (CoreVisit.mapSigWith_armTL Wk hin hout hi ho (⟨v, 1, fun _ => 1, v.σ⟩ : CoreVisit.Of Wk) a b)).symm
      rw [e]
      exact RowVisits.tensorL ih (show CExpr.mapSig f v.node = _ by rw [hn]; rfl)
  | @tensorR v a b _ hn ih =>
      have e : (v.tensorR Wk.ws Wk.AL a b).mapNode f =
          (v.mapNode f).tensorR (Wk.mapSigWith f i o).ws (Wk.mapSigWith f i o).AL (CExpr.mapSig f a)
            (CExpr.mapSig f b) :=
        (congrArg CoreVisit.row
          (CoreVisit.mapSigWith_armTR Wk (⟨v, 1, fun _ => 1, v.σ⟩ : CoreVisit.Of Wk) a b hin hout)).symm
      rw [e]
      exact RowVisits.tensorR ih (show CExpr.mapSig f v.node = _ by rw [hn]; rfl)

include hf hin hi ho in
/-- **The mapped root of a core read from a node of the text is the root of the walk at the permutations `i`, `o` read
from the mapped node.** -/
theorem coreAtMapSigWith_armCR_ofRow (V : RowVisit S H Z (fun z => (Wk.AL z).Sel) d) (cl U : CExpr S) (t β : ℕ) :
    (CoreVisit.mapSigWith f Wk i o (CoreVisit.armCR Wk (CoreVisit.ofRow Wk V) cl U), t, β) =
      (CoreVisit.armCR (Wk.mapSigWith f i o) (CoreVisit.ofRow (Wk.mapSigWith f i o) (V.mapNode f))
        (CExpr.mapSig f cl) (CExpr.mapSig f U), t, β) := by
  rw [← CoreVisit.mapSigWith_armCR Wk hf hin hi ho, CoreVisit.mapSigWith_ofRow Wk hf hin hi ho]
  rfl

end Rows

section Push

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type}
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (Wk : CoreWalk R S H d mv Z) {α β : Type}

/-- **A relation of the visits read at the mapped visits of the walk at the permutations `i`, `o` reads back as the
relation.** -/
theorem pushVisit_comp_mapSigWith {f : Fin S.coupons → Fin S'.coupons} (hf : Function.Injective f) (i o : CExpr S' → H)
    (oc : CoreVisit.Of Wk → α → β → Z → Prop) :
    (fun w => PushVisit f Wk oc (CoreVisit.mapSigWith f Wk i o w)) = oc :=
  pushVisit_comp_mapSig f Wk hf oc

end Push

end SymPlGH.Evaluation.Odd.Record
