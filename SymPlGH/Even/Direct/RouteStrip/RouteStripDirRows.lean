module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripSupport
public import SymPlGH.Even.Direct.Route.RouteBentRows
public import SymPlGH.Even.Direct.Route.RouteTransportDirs

/-!
# The directions of the bent strip of a transport visit are defined exactly at the reached columns

See Lemmas 14.32, 14.36 and 14.37
(the mirror), read at the lifts of the route (Lemmas 13.25 and 14.37).

The rows of the typed bent strip at a strip selection that is the mirror of the travelling part of a selected input
followed by a selected output are the transport strip rows (`transportStripRow`), so at total lines they do not vanish
(`transportStripRow_ne_zero`). A nonzero row of the bent strip of a transport visit lies in the bank, since the strip
entries represent it (`TransportStripRows.rep_of_ne_zero`). So the label of the directions of the bent strip is defined
exactly at the reached columns (`stripDir_routeStripNest_ne_last_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

section Bank

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm R} {laws : (C.datum f conj).Laws} {q : ℕ}
  {CL : RecordCodeLegs (C.datum f conj) laws q} {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (2 * names.length) → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a}
  {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A}
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {P : ProbeTables M hsize Λ val} {N : ℕ}
  {D : (Fin N → Fin q) → Prop} {op : Fin q → Fin q → Fin q → Fin q}

/-- **A nonzero row of the bent strip of a transport visit lies in the bank** at a reached column and a tuple of the
domain: the strip entry represents it (Lemma 14.37). -/
theorem TransportStripRows.rep_of_ne_zero {l : Equiv.Perm R} {okT : Fin M.blocks → Prop}
    {ent : Fin M.blocks → (Fin N → Fin q) → P.Entry} {x : Fin M.blocks → (Fin N → Fin q) → M.PRow}
    (Rt : TransportStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent x)
    (col : Fin M.blocks) (z : Fin N → Fin q) (hok : okT col) (hz : D z) (hxz : x col z ≠ 0) :
    ∃ (r : Fin P.n) (μ : L.K), μ ≠ 0 ∧ x col z = μ • P.rep r := by
  have hrep := Rt.hrep col z hok hz
  rw [Rt.hx col z hok hz] at hrep
  obtain ⟨g, r, hg⟩ := (P.represents_some_iff hrep).mpr hxz
  have h := hrep.2
  rw [hg] at h
  exact ⟨r, ((val g : L.Kˣ) : L.K), Units.ne_zero _, h.symm⟩

end Bank

section States

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)) (laws : (TD.datum f conj).Laws)
  (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)

include hfT hc in
/-- **The label of the directions of the bent strip is defined exactly at the reached columns**
(Lemmas 14.32, 14.36 and 14.37): at a strip selection `w z` that is the mirror over `TD.lo` of the
travelling part of a selected input `su z`
followed by a selected output `sv z`, whose tail has the slots of the travelling part and whose letters are lines, the
row of the typed bent strip is the transport strip row, nonzero at total lines (`transportStripRow_ne_zero`); where the
columns `ok` hold the nonzero rows lie in the bank (`hin`, the producer `TransportStripRows.rep_of_ne_zero`), so the
label of the directions is not the last exactly at them (`ProbeTables.stripDir_ne_last_iff`). -/
theorem stripDir_routeStripNest_ne_last_iff {M : MoritaLines (TD.datum f conj) laws} {hsize : ∀ c, 0 < M.size c}
    (ML : MultLines M hsize) {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Pt : ProbeTables M hsize Λ val)
    (TQ : Letter → Prop)
    (natT : ∀ x, TQ x → ∀ M, TD.CodeNatural (stateTpIdx TD H s hTC cur m₀ x M))
    (codeT : ∀ x, TQ x → ∀ M
      (hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).1.map TD.lo =
        [stateLo TD s M x, stateCl TD s cur m₀ M])
      (hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).2.map TD.lo =
        [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x]),
      TD.LetterCode (stateLo TD s M x) (stateCl TD s cur m₀ M) (stateCl TD s cur m₀ (stateTr κ s cur m₀ x M))
        (TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout))
    (unitT : ∀ x, TQ x → ∀ M
      (hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).1.map TD.lo =
        [stateLo TD s M x, stateCl TD s cur m₀ M])
      (hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).2.map TD.lo =
        [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x]),
      TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout *
        (TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout)ᴴ = 1)
    (hfar : ∀ a, (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ Q,
      M.isLine (stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)))
    (hdual : ∀ a, (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ Q, M.isLine (stateLoT TD s Q a))
    (hrow : ∀ x, M.isLine x → ∀ (j : Fin ((TD.datum f conj).readerCount x)) (c : Fin M.blocks),
      ∃ c', 0 < M.mult x j c c')
    (Y : Word) (hY : ∀ a ∈ Y, ∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) (N : ℕ)
    (hF : Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N))
    {Nz qz : ℕ} (su sv w : (Fin Nz → Fin qz) → SelWord (TD.datum f conj))
    (hw : ∀ z, w z = mirSel TD.lo Y ((su z).take Y.length) ++ sv z)
    (hlw : ∀ z, SelWord.letters (w z) =
      PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
        (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) Y.reverse N
        [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)])
    (ok : Fin M.blocks → Prop) (col : Fin M.blocks) (z : Fin Nz → Fin qz)
    (ht : ok col → ((su z).take Y.length).length = Y.length)
    (hsl : ok col → (sv z).tail.map (fun x => x.2.val) = ((su z).take Y.length).map (fun x => x.2.val))
    (hlS : ok col → ∀ x ∈ sv z, M.isLine x.1)
    (hin : ok col → ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) 1 (w z) (hlw z) col ≠ 0 →
      ∃ (r : Fin Pt.n) (μ : L.K), μ ≠ 0 ∧ ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) 1 (w z) (hlw z) col = μ • Pt.rep r) :
    Pt.stripDir ok (fun col z => ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) 1 (w z) (hlw z) col) col z ≠ Fin.last _ ↔
      ok col := by
  have key : ∀ (w' : SelWord (TD.datum f conj)) (e : w' = mirSel TD.lo Y ((su z).take Y.length) ++ sv z)
      (h' : SelWord.letters w' =
        PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
          (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) Y.reverse N
          [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]),
      ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) 1 w' h' col =
      transportStripRow ML TD.lo Y N (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) su sv col z := by
    intro w' e h'
    subst e
    exact (transportStripRow_of ML TD.lo Y N
      (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) su sv col z h').symm
  refine Pt.stripDir_ne_last_iff ok _ col z (fun hok => ?_) hin
  show ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)
    (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) 1 (w z) (hlw z) col ≠ 0
  rw [key (w z) (hw z) (hlw z)]
  exact transportStripRow_ne_zero TD H s hTC f conj mate hfT hc laws hcs hct hm₀ ML TQ natT codeT unitT hfar hdual
    hrow Y hY N (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF)
    (consistent_routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) su sv col z (ht hok) (hsl hok) (hlS hok)
    (by rw [← hw z]; exact hlw z)

end States

end SymPlGH.Record.Direct
