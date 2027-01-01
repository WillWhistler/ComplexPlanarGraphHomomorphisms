module

public import SymPlGH.Even.Direct.Core.CoreWalkMapSig
public import SymPlGH.Even.Direct.RouteCore.RouteCoreDirs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafInputs

/-!
# The walk of an island core with its coupons mapped, at chosen input and output permutations

Lemmas 14.22, 14.36 and 14.37, read along a map of coupon signatures keeping the words of the
coupons (as the embedding of a datum into the datum with mirrors).

The walk of a core with its coupons mapped reads the input and output permutations of an expression at its preimage
(`CoreWalk.mapSig`). All other permutations `i`, `o` agreeing with them on the mapped expressions give a walk with the
same arms on the mapped visits (`CoreWalk.mapSigWith`, `CoreVisit.mapSigWith_armCR`, …), so the visits reached from a
mapped root are the maps of the visits reached (`CoreReachedAt.mapSigWith`), and the children of the word subdivisions
are the maps of the children (`CoreVisit.mapSigWith_stripChild`). At the route `o` is the output permutation of the
expression with mirrors at every node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)

section CoreWalks

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type}
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}

/-- **The walk of a core with its coupons mapped, at the input and output permutations `i` and `o`.** -/
def CoreWalk.mapSigWith (Wk : CoreWalk R S H d mv Z) (i o : CExpr S' → H) : CoreWalk R S' H d mv Z :=
  { Wk.mapSig f with inProgram := i, outP := o }

variable (Wk : CoreWalk R S H d mv Z) (i o : CExpr S' → H)

/-- **A visit with its node mapped**, as a visit of the walk at the permutations `i` and `o`. -/
def CoreVisit.mapSigWith (v : CoreVisit.Of Wk) : CoreVisit.Of (Wk.mapSigWith f i o) :=
  ⟨⟨CExpr.mapSig f v.row.node, v.row.off, v.row.ρ, v.row.y, v.row.σ⟩, v.s, v.tw, v.sv⟩

variable {f} (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k) {i o} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c)
  (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)

/-- Mapping visits at chosen permutations commutes with the left arm of a composite. -/
theorem CoreVisit.mapSigWith_armCL (v : CoreVisit.Of Wk) (a b : CExpr S) :
    CoreVisit.armCL (Wk.mapSigWith f i o) (CoreVisit.mapSigWith f Wk i o v) (CExpr.mapSig f a) (CExpr.mapSig f b) =
      CoreVisit.mapSigWith f Wk i o (CoreVisit.armCL Wk v a b) := by
  simp only [CoreVisit.armCL, RowVisit.compL, CoreVisit.mapSigWith, nVars_mapSig]

variable [Group H] in
include hf hin hi ho in
/-- Mapping visits at chosen permutations commutes with the right arm of a composite. -/
theorem CoreVisit.mapSigWith_armCR (v : CoreVisit.Of Wk) (a b : CExpr S) :
    CoreVisit.armCR (Wk.mapSigWith f i o) (CoreVisit.mapSigWith f Wk i o v) (CExpr.mapSig f a) (CExpr.mapSig f b) =
      CoreVisit.mapSigWith f Wk i o (CoreVisit.armCR Wk v a b) := by
  have hi' : ∀ c, (Wk.mapSigWith f i o).inProgram (CExpr.mapSig f c) = Wk.inProgram c := hi
  have ho' : ∀ c, (Wk.mapSigWith f i o).outP (CExpr.mapSig f c) = Wk.outP c := ho
  have hH : ∀ z c, (Wk.mapSigWith f i o).HoutL z (CExpr.mapSig f c) = Wk.HoutL z c := Wk.mapSig_HoutL hf
  simp only [CoreVisit.armCR, RowVisit.compR, CoreVisit.mapSigWith, nVars_mapSig, nWord_mapSig, hi']
  congr 2
  funext z
  exact outOL_mapSig f (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act hi' ho' Wk.ws (Wk.AL z) (hH z) hin a _ _
    _ _

variable [Group H] in
include hin hout hi ho in
/-- Mapping visits at chosen permutations commutes with the left arm of a tensor. -/
theorem CoreVisit.mapSigWith_armTL (v : CoreVisit.Of Wk) (a b : CExpr S) :
    CoreVisit.armTL (Wk.mapSigWith f i o) (CoreVisit.mapSigWith f Wk i o v) (CExpr.mapSig f a) (CExpr.mapSig f b) =
      CoreVisit.mapSigWith f Wk i o (CoreVisit.armTL Wk v a b) := by
  have hi' : ∀ c, (Wk.mapSigWith f i o).inProgram (CExpr.mapSig f c) = Wk.inProgram c := hi
  have ho' : ∀ c, (Wk.mapSigWith f i o).outP (CExpr.mapSig f c) = Wk.outP c := ho
  simp only [CoreVisit.armTL, RowVisit.tensorL, CoreVisit.mapSigWith, nVars_mapSig, hi', ho', inLen_mapSig f hin,
    outLenC_mapSig f hout,
    topCL_mapSig f (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act hi' ho']
  rfl

/-- Mapping visits at chosen permutations commutes with the right arm of a tensor. -/
theorem CoreVisit.mapSigWith_armTR (v : CoreVisit.Of Wk) (a b : CExpr S) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    CoreVisit.armTR (Wk.mapSigWith f i o) (CoreVisit.mapSigWith f Wk i o v) (CExpr.mapSig f a) (CExpr.mapSig f b) =
      CoreVisit.mapSigWith f Wk i o (CoreVisit.armTR Wk v a b) := by
  simp only [CoreVisit.armTR, RowVisit.tensorR, CoreVisit.mapSigWith, nVars_mapSig, nWord_mapSig, inLen_mapSig f hin,
    outLenC_mapSig f hout]
  rfl

variable [Group H] in
include hin hout hi ho in
/-- Mapping visits at chosen permutations commutes with the strip child. -/
theorem CoreVisit.mapSigWith_stripChild (v : CoreVisit.Of Wk) :
    CoreVisit.stripChild (Wk.mapSigWith f i o) (CoreVisit.mapSigWith f Wk i o v) =
      CoreVisit.mapSigWith f Wk i o (CoreVisit.stripChild Wk v) := by
  obtain ⟨⟨c, off, ρ, y, σ⟩, s, tw, sv⟩ := v
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | ⟨a, b⟩
  all_goals try rfl
  rcases a with _ | _ | _ | w₁ | _ | _ | _ | _ | _
  all_goals rcases b with _ | _ | _ | w₂ | _ | _ | _ | _ | ⟨C, e⟩
  all_goals try first
    | rfl
    | exact CoreVisit.mapSigWith_armTL Wk hin hout hi ho ⟨⟨_, off, ρ, y, σ⟩, s, tw, sv⟩ _ (.identity w₂)
    | exact CoreVisit.mapSigWith_armTL Wk hin hout hi ho ⟨⟨_, off, ρ, y, σ⟩, s, tw, sv⟩ (.identity w₁)
        (.identity w₂)
  all_goals (try rcases e with _ | _ | _ | w₂ | _ | _ | _ | _ | _)
  all_goals try rfl
  show CoreVisit.armTL (Wk.mapSigWith f i o) (CoreVisit.armTR (Wk.mapSigWith f i o) (CoreVisit.mapSigWith f Wk i o _)
    (CExpr.mapSig f (.identity w₁)) (CExpr.mapSig f (.tensor C (.identity w₂)))) (CExpr.mapSig f C)
    (CExpr.mapSig f (.identity w₂)) = _
  rw [CoreVisit.mapSigWith_armTR Wk _ _ _ hin hout, CoreVisit.mapSigWith_armTL Wk hin hout hi ho]
  rfl

variable [Group H] in
include hf hin hi ho in
/-- **A node of the walk of the text read as a visit, with its node mapped, is the mapped node read as a visit of the
walk at the permutations `i` and `o`.** -/
theorem CoreVisit.mapSigWith_ofRow (V : RowVisit S H Z (fun z => (Wk.AL z).Sel) d) :
    CoreVisit.mapSigWith f Wk i o (CoreVisit.ofRow Wk V) =
      CoreVisit.ofRow (Wk.mapSigWith f i o) ⟨CExpr.mapSig f V.node, V.off, V.ρ, V.y, V.σ⟩ := by
  have hi' : ∀ c, (Wk.mapSigWith f i o).inProgram (CExpr.mapSig f c) = Wk.inProgram c := hi
  have ho' : ∀ c, (Wk.mapSigWith f i o).outP (CExpr.mapSig f c) = Wk.outP c := ho
  have hH : ∀ z c, (Wk.mapSigWith f i o).HoutL z (CExpr.mapSig f c) = Wk.HoutL z c := Wk.mapSig_HoutL hf
  simp only [CoreVisit.mapSigWith, CoreVisit.ofRow, hi']
  congr 1
  funext z
  exact (outOL_mapSig f (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act hi' ho' Wk.ws (Wk.AL z) (hH z) hin
    V.node _ _ _ _).symm

end CoreWalks

section Reached

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val) {f}

/-- **The probe evaluator of a core with its coupons mapped, at the permutations `i` and `o`**: that of the walk with
the coupons mapped. -/
def CoreEval.mapSigWith (i o : CExpr S' → H) : CoreEval (Wk.mapSigWith f i o) M hsize Λ val where
  P := Ev.P
  isLocal := (Ev.mapSig f).isLocal
  isStripP := (Ev.mapSig f).isStripP
  LH := (Ev.mapSig f).LH
  SH := (Ev.mapSig f).SH
  PH := (Ev.mapSig f).PH

variable (f) in
/-- A pair of a visit with its first token and the index of its first definition, with the visit mapped into the
walk at the permutations `i` and `o`. -/
def coreAtMapSigWith (i o : CExpr S' → H) (p : CoreVisit.Of Wk × ℕ × ℕ) : CoreVisit.Of (Wk.mapSigWith f i o) × ℕ × ℕ :=
  (CoreVisit.mapSigWith f Wk i o p.1, p.2.1, p.2.2)

variable (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  (leafL : ℕ → Bool) {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c)
  (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)

include hf hin hout hc hi ho in
/-- **The visits reached from a mapped root in the walk at the permutations `i` and `o` are the maps of the visits
reached.** -/
theorem CoreReachedAt.mapSigWith (nC : ℕ) {p₀ p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries p₀ p) :
    CoreReachedAt (Wk.mapSigWith f i o) (Ev.mapSigWith i o) leafL nC carries' (coreAtMapSigWith f i o p₀)
      (coreAtMapSigWith f i o p) :=
  walkVisits_mapSig f hc leafL (node := fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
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

end Reached

end SymPlGH.Evaluation.Odd.Record
