module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripDirRows

/-!
# The directions of the bent strip of a transport visit at the nested bent strip of the route

Section 14, Lemmas 14.36 and 14.37 in the case of a string passing a node (the mirror), read at the lifts of the route
(Lemma 14.24).

When the rows of the bent strip of a transport visit (`TransportStripRows`) are the probe rows of the nested bent strip
of the route at a strip selection that is the mirror of the travelling part of a selected input followed by a selected
output, the label of the directions is defined exactly at the reached columns on the domain
(`TransportStripRows.stripDir_routeStripNest_ne_last_iff`): `stripDir_routeStripNest_ne_last_iff`, the nonzero rows
lying in the bank (`TransportStripRows.rep_of_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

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
/-- **The label of the directions of the bent strip of a transport visit is defined exactly at the reached columns**
(Lemma 14.36, the case of a string passing a node; Lemma 14.37): at rows of the bent strip that are the probe rows of
the nested bent strip of
the route at the mirror of the travelling part of a selected input followed by a selected output
(`stripDir_routeStripNest_ne_last_iff`), the nonzero rows at the reached columns lying in the bank
(`TransportStripRows.rep_of_ne_zero`). -/
theorem TransportStripRows.stripDir_routeStripNest_ne_last_iff {M : MoritaLines (TD.datum f conj) laws}
    {hsize : ∀ c, 0 < M.size c}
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
    {CL : RecordCodeLegs (TD.datum f conj) laws qz}
    {A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    {readers : Fin (2 * κ.names.length) → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {d : ℕ} {code : (TD.datum f conj).Perms ↪ Fin d} {hr : ∀ a, readers a ≤ d}
    {K : LoopCaps (TD.datum f conj) laws (routeLifted TD f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A}
    {D : (Fin Nz → Fin qz) → Prop} {op : Fin qz → Fin qz → Fin qz → Fin qz} {l : Equiv.Perm V}
    {okT : Fin M.blocks → Prop} {ent : Fin M.blocks → (Fin Nz → Fin qz) → Pt.Entry}
    (Rt : TransportStripRows TD f conj s laws CL C₀ A act readers hreaders code hr K ML Pt D op l okT ent
      (fun col z => ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) 1 (w z) (hlw z) col))
    (ht : ∀ col z, okT col → D z → ((su z).take Y.length).length = Y.length)
    (hsl : ∀ col z, okT col → D z →
      (sv z).tail.map (fun x => x.2.val) = ((su z).take Y.length).map (fun x => x.2.val))
    (hlS : ∀ col z, okT col → D z → ∀ x ∈ sv z, M.isLine x.1)
    (col : Fin M.blocks) (z : Fin Nz → Fin qz) (hz : D z) :
    Pt.stripDir okT (fun col z => ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) 1 (w z) (hlw z) col) col z ≠ Fin.last _ ↔
      okT col :=
  SymPlGH.Record.Direct.stripDir_routeStripNest_ne_last_iff (TD := TD) (H := H) (s := s) (hTC := hTC) (f := f)
    (conj := conj) (mate := mate)
    (hfT := hfT) (hc := hc) (laws := laws) (hcs := hcs) (hct := hct) (hm₀ := hm₀) (ML := ML) (Pt := Pt) (TQ := TQ)
    (natT := natT) (codeT := codeT) (unitT := unitT) (hfar := hfar) (hdual := hdual) (hrow := hrow) (Y := Y)
    (hY := hY) (N := N) (hF := hF) (su := su) (sv := sv) (w := w) (hw := hw) (hlw := hlw) (ok := okT) (col := col)
    (z := z) (ht := fun h => ht col z h hz) (hsl := fun h => hsl col z h hz) (hlS := fun h => hlS col z h hz)
    (hin := fun h hne => Rt.rep_of_ne_zero col z h hz hne)

end States

end SymPlGH.Record.Direct
