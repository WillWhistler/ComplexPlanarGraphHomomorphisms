module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreNativeAll
public import SymPlGH.Even.Direct.Core.CoreWalkMapSigWithNative
public import SymPlGH.Evaluation.Odd.Record.Core.CoreTensorOut

/-!
# The reached output left blocks at the tensor products of a core of the route

Lemma 14.36 (in its proof every requested column stays in `C_0`, and a change of column at a tensor product runs
through an old word), Lemmas 14.36 and 14.37, read in the labelled frame of Section 14.

At a reached tensor product `f ⊗ g` of a core of the route of the kind of a tensor product, when the right arm has its
rows at its lift (`RouteVisitRows`) on an output word whose permutation is the output permutation of `g`, a nonzero
entry of the right arm at a reached column has its output left block as the left block at the column of a selected
word of line letters read from the left lift of the output of `g`, so that block is reached at that lift
(`routeCoreTensor_reached_rows`). The walk of a core with its coupons mapped into the signature with mirrors, at
permutations agreeing with those of the walk on the mapped expressions, has the same entries, arms, lifts and output
permutations at the mapped visits; so the reached output left blocks of the walk follow from the rows of the right
arms at the mapped walk (`routeCore_hreach_mapSigWith`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' N : ℕ}
  {mv : (C.datum f conj).Perms → Equiv.Perm R → List (Σ a : Fin (2 * names.length), Fin (readers a)) →
    List (Σ a : Fin (2 * names.length), Fin (readers a))}
  (ok : Equiv.Perm R → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (localL stripL leafL : ℕ → Bool) (nC : ℕ)

/-- **The reached output left blocks at the tensor products of a core of the route, from the rows of the right
arms** (Lemmas 14.36 and 14.37): when at every reached tensor product `f ⊗ g` of the kind of a tensor product the
right arm has its rows at its lift on an output word whose permutation is the output permutation of `g`, the output
left block of a nonzero entry of the right arm at a reached column and a tuple of the domain is reached at the left
lift of the output of `g`. -/
theorem routeCoreTensor_reached_rows {S' : CouponSignature (2 * names.length)}
    (Wk : CoreWalk (C.datum f conj) S' (Equiv.Perm R) d' mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
    (hokR : ∀ ρ c, ok ρ c ↔ (routeLifted C f conj s).Reached M ρ c) (carries : Fin S'.coupons → Bool)
    (p₀ : CoreVisit.Of Wk × ℕ × ℕ)
    (hrows : ∀ w tv st f₁ g₁, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .tensor f₁ g₁ →
      coreKind localL stripL leafL (.tensor f₁ g₁) = .tensor →
        ∃ Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id
          (CoreVisit.armTR Wk w f₁ g₁), Wk.outP g₁ = wordPerm (routeLifted C f conj s).σ Rw.v) :
    ∀ w tv st f₁ g₁, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .tensor f₁ g₁ →
      coreKind localL stripL leafL (.tensor f₁ g₁) = .tensor → ∀ col z g₂ r', ok w.row.ρ col → D z →
        CoreVisit.entryOf Wk Ev (CoreVisit.armTR Wk w f₁ g₁) z col = some (some (g₂, r')) →
          ok (permLift (Wk.outP g₁) w.row.ρ) (Ev.P.outLeft r') := by
  intro w tv st f₁ g₁ hw hc hk col z g₂ r' hcol hz he
  obtain ⟨Rw, hW⟩ := hrows w tv st f₁ g₁ hw hc hk
  have hrep := Rw.hrep col z hcol hz
  obtain ⟨W, posW, hl, hWl, hW₁⟩ := CoreVisit.tensorOut_of_represents (routeLifted C f conj s) hreaders ML Wk Ev w
    f₁ g₁ hW col z g₂ r' (Rw.tv z) (Rw.htv z) _ hrep (Rw.hl z hz) he
  rw [hokR, ← hl]
  exact LiftedLetters.Reached.append ((hokR _ _).1 hcol) W posW hWl hW₁

/-- **The reached output left blocks at the tensor products of a core, from the rows of the right arms at the walk
with the coupons mapped** (Lemmas 14.36 and 14.37): for a walk with its coupons mapped by an injective map keeping
the words of the coupons, at permutations agreeing with those of the walk on the mapped expressions, when every
reached tensor product of the kind of a tensor product of the mapped walk has the rows of its right arm on an output
word whose permutation is the output permutation of the arm, the output left blocks of the nonzero entries of the
right arms at the reached tensor products of the kind of a tensor product of the walk are reached at the left lifts
of the outputs of the arms (`routeCoreTensor_reached_rows` at the mapped walk, with its entries, arms, lifts and
output permutations at the mapped visits). -/
theorem routeCore_hreach_mapSigWith {S₀ S' : CouponSignature (2 * names.length)} {emb : Fin S₀.coupons → Fin S'.coupons}
    (hemb : Function.Injective emb) (hin : ∀ k, S'.input (emb k) = S₀.input k)
    (hout : ∀ k, S'.output (emb k) = S₀.output k)
    (Wk : CoreWalk (C.datum f conj) S₀ (Equiv.Perm R) d' mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
    {i o : CExpr S' → Equiv.Perm R} (hi : ∀ c, i (CExpr.mapSig emb c) = Wk.inProgram c)
    (ho : ∀ c, o (CExpr.mapSig emb c) = Wk.outP c)
    (hokR : ∀ ρ c, ok ρ c ↔ (routeLifted C f conj s).Reached M ρ c) {carries₀ : Fin S₀.coupons → Bool}
    {carries : Fin S'.coupons → Bool} (hcar : ∀ k, carries (emb k) = carries₀ k) (p₀ : CoreVisit.Of Wk × ℕ × ℕ)
    (hrows : ∀ w tv st f₁ g₁, CoreReachedAt (Wk.mapSigWith emb i o) (Ev.mapSigWith (f := emb) i o) leafL nC carries
      (coreAtMapSigWith emb i o p₀) (w, tv, st) → w.row.node = .tensor f₁ g₁ →
      coreKind localL stripL leafL (.tensor f₁ g₁) = .tensor →
        ∃ Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML (Wk.mapSigWith emb i o)
          (Ev.mapSigWith (f := emb) i o) ok D op id (CoreVisit.armTR (Wk.mapSigWith emb i o) w f₁ g₁),
          (Wk.mapSigWith emb i o).outP g₁ = wordPerm (routeLifted C f conj s).σ Rw.v) :
    ∀ w tv st f₁ g₁, CoreReachedAt Wk Ev leafL nC carries₀ p₀ (w, tv, st) → w.row.node = .tensor f₁ g₁ →
      coreKind localL stripL leafL (.tensor f₁ g₁) = .tensor → ∀ col z g₂ r', ok w.row.ρ col → D z →
        CoreVisit.entryOf Wk Ev (CoreVisit.armTR Wk w f₁ g₁) z col = some (some (g₂, r')) →
          ok (permLift (Wk.outP g₁) w.row.ρ) (Ev.P.outLeft r') := by
  have H := routeCoreTensor_reached_rows C f conj s laws CL C₀ A act readers hreaders code hr K ML ok D op localL
    stripL leafL nC (Wk.mapSigWith emb i o) (Ev.mapSigWith (f := emb) i o) hokR carries (coreAtMapSigWith emb i o p₀)
    hrows
  intro w tv st f₁ g₁ hw hc hk col z g₂ r' hcol hz he
  have hw' := CoreReachedAt.mapSigWith Ev hemb hin hout hcar leafL hi ho nC hw
  have hc' : (CoreVisit.mapSigWith emb Wk i o w).row.node = .tensor (CExpr.mapSig emb f₁) (CExpr.mapSig emb g₁) := by
    show CExpr.mapSig emb w.row.node = _
    rw [hc]
    rfl
  have hk' : coreKind localL stripL leafL (.tensor (CExpr.mapSig emb f₁) (CExpr.mapSig emb g₁)) = .tensor :=
    (coreKind_mapSig emb localL stripL leafL (.tensor f₁ g₁)).trans hk
  have he' : CoreVisit.entryOf (Wk.mapSigWith emb i o) (Ev.mapSigWith (f := emb) i o)
      (CoreVisit.armTR (Wk.mapSigWith emb i o) (CoreVisit.mapSigWith emb Wk i o w) (CExpr.mapSig emb f₁)
        (CExpr.mapSig emb g₁)) z col =
        some (some (g₂, r')) := by
    rw [CoreVisit.mapSigWith_armTR Wk w f₁ g₁ hin hout]
    rw [show CoreVisit.entryOf (Wk.mapSigWith emb i o) (Ev.mapSigWith (f := emb) i o) (CoreVisit.mapSigWith emb Wk i o
      (CoreVisit.armTR Wk w f₁ g₁)) z col = CoreVisit.entryOf Wk Ev (CoreVisit.armTR Wk w f₁ g₁) z col from
      Ev.mapSigWith_eval hemb hout hi ho z (CoreVisit.armTR Wk w f₁ g₁).row.node _ _ _ _ _ _ _]
    exact he
  have h := H (CoreVisit.mapSigWith emb Wk i o w) tv st (CExpr.mapSig emb f₁) (CExpr.mapSig emb g₁) hw' hc' hk' col
    z g₂ r' hcol hz he'
  have hoe : (Wk.mapSigWith emb i o).outP (CExpr.mapSig emb g₁) = Wk.outP g₁ := ho g₁
  rw [hoe] at h
  exact h

end SymPlGH.Record.Direct
