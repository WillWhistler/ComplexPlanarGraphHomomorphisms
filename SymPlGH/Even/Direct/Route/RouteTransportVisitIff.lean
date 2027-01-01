module

public import SymPlGH.Even.Direct.Route.RouteTransportNestDirs
public import SymPlGH.Even.Direct.Route.RouteTransportVisitLines

/-!
# The directions of the bent strip of a transport visit at the decorated strip selection

Section 14, Lemmas 14.36 and 14.37 in the case of a string passing a node (the mirror), read at the lifts of the route
(Lemmas 14.24 and 14.37).

At a transport node of the decorated program, the strip selection of the bent transport (the genuine dual of the node
without its first letter, followed by the selected letter of the bounded read and the travelling part of the node) is
the mirror of the travelling part of the selected word followed by the selected output (`den_tail_eq_mirSel`). Its
travelling part has the length of the travelling word, the selected output has the slots of the travelling part
after its first letter, and its letters are lines (`transportVisit_take_length`, `transportVisit_tail_slots`,
`transportVisit_lines`). So at the rows of a transport visit at this selection the label of the directions is
defined exactly at the reached columns (`TransportStripRows.stripDir_transportVisit_ne_last_iff`).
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
/-- **The label of the directions of the bent strip of a transport visit at the decorated strip selection is defined
exactly at the reached columns** (Lemma 14.36, the case of a string passing a node; Lemma 14.37): at a transport node
`(i, !fb)` of the
decorated program whose travelling letters are transport letters (`hY`), at the strip selection of the bent transport
at the readings `Dr z` (the genuine dual of the node without its first letter, then the selected letter `m z` of the
current and the travelling part), when the currents of the states are lines (`hcl`). -/
theorem TransportStripRows.stripDir_transportVisit_ne_last_iff {M : MoritaLines (TD.datum f conj) laws}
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
    (hcl : ∀ N, M.isLine (stateCl TD s cur m₀ N))
    (P' : DecoProgram) (i : ℕ) (fb : Bool) {Q' : Letter → Prop} {E : Σ u v, OExpr (TD.datum f conj).signature u v}
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E)
    (hY : ∀ a ∈ (pw (eraseDecorated P') i (!fb)).dropLast, ∃ x, TQ x ∧ untypeL a = canonLetter κ.names x)
    (hF : Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate
      (pw (eraseDecorated P') i (!fb)).dropLast (lastCur (pw (eraseDecorated P') i (!fb)))))
    {Nz qz : ℕ} (Dr : (Fin Nz → Fin qz) → DecoReading (TD.datum f conj))
    (hDs : ∀ z g t, (((Dr z).selOf g (DecoLetter.dual t)).2 : ℕ) = ((Dr z).selOf g t).2)
    (hDlo : ∀ z x, (Dr z).lo x = TD.lo x)
    (g : (Fin Nz → Fin qz) → (TD.datum f conj).Perms)
    (m : (Fin Nz → Fin qz) → Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
    (hm : ∀ z, (m z).1 = stateCl TD s cur m₀ (trW (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
      (lastCur (pw (eraseDecorated P') i (!fb)))))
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
      (fun col z => ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate
          (pw (eraseDecorated P') i (!fb)).dropLast (lastCur (pw (eraseDecorated P') i (!fb))))
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _ hF) 1
        ((DecoSel.den P' (Dr z) (.ref i (g z) (!fb))).tail ++ m z :: (DecoSel.den P' (Dr z) (.ref i (g z) fb)).dropLast)
        (letters_stripSel_route TD H s hTC f conj hcs hct hm₀ mate P' i fb (Dr z) hT (hDs z) (hDlo z) (g z) (m z)
          (hm z)) col))
    (col : Fin M.blocks) (z : Fin Nz → Fin qz) (hz : D z) :
    Pt.stripDir okT (fun col z => ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate
          (pw (eraseDecorated P') i (!fb)).dropLast (lastCur (pw (eraseDecorated P') i (!fb))))
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _ hF) 1
        ((DecoSel.den P' (Dr z) (.ref i (g z) (!fb))).tail ++ m z :: (DecoSel.den P' (Dr z) (.ref i (g z) fb)).dropLast)
        (letters_stripSel_route TD H s hTC f conj hcs hct hm₀ mate P' i fb (Dr z) hT (hDs z) (hDlo z) (g z) (m z)
          (hm z)) col) col z ≠ Fin.last _ ↔ okT col := by
  have hpw := pw_snoc_of_transportNodeT TD H s hTC f conj hcs hct hm₀ mate P' i fb hT
  have hlo : ∀ y ∈ (pw (eraseDecorated P') i (!fb)).dropLast, ∀ N, M.isLine (stateLoT TD s N y) :=
    fun y hy N => hdual y (hY y hy) N
  exact Rt.stripDir_routeStripNest_ne_last_iff (TD := TD) (H := H) (s := s) (hTC := hTC) (f := f) (conj := conj)
    (mate := mate) (hfT := hfT) (hc := hc) (laws := laws) (hcs := hcs) (hct := hct) (hm₀ := hm₀) (ML := ML) (Pt := Pt)
    (TQ := TQ) (natT := natT) (codeT := codeT) (unitT := unitT) (hfar := hfar) (hdual := hdual) (hrow := hrow)
    (Y := (pw (eraseDecorated P') i (!fb)).dropLast) (hY := hY) (N := lastCur (pw (eraseDecorated P') i (!fb)))
    (hF := hF) (su := fun z => DecoSel.den P' (Dr z) (.ref i (g z) fb))
    (sv := fun z => m z :: (DecoSel.den P' (Dr z) (.ref i (g z) fb)).dropLast)
    (w := fun z => (DecoSel.den P' (Dr z) (.ref i (g z) (!fb))).tail ++ m z ::
      (DecoSel.den P' (Dr z) (.ref i (g z) fb)).dropLast)
    (hw := fun z => by
      rw [den_tail_eq_mirSel P' (Dr z) TD.lo (hDs z) (hDlo z) i (g z) fb _ _ hpw])
    (hlw := fun z => letters_stripSel_route TD H s hTC f conj hcs hct hm₀ mate P' i fb (Dr z) hT (hDs z) (hDlo z)
      (g z) (m z) (hm z))
    (ht := fun _ z _ _ => transportVisit_take_length TD H s hTC f conj hcs hct hm₀ mate P' i fb (Dr z) hT (g z))
    (hsl := fun _ z _ _ => transportVisit_tail_slots TD H s hTC f conj hcs hct hm₀ mate P' i fb (Dr z) hT (g z) (m z))
    (hlS := fun _ z _ _ => transportVisit_lines TD H s hTC f conj hcs hct hm₀ mate P' i fb (Dr z) hT (hDlo z) (g z)
      (m z) (hm z) (Mo := M) hcl hlo)
    col z hz

end States

end SymPlGH.Record.Direct
