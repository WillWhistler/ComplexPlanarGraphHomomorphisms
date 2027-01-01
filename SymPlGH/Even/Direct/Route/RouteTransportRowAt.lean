module

public import SymPlGH.Even.Direct.Route.RouteBentDeco
public import SymPlGH.Even.Direct.Route.RouteBentRows
public import SymPlGH.Even.Direct.Route.RouteTransportRows
/-!
# The row of the bent strip of a transport visit at one tuple

Section 14, Lemmas 14.36 and 14.37 (the finite bank of directions), at the lifts of the letters.

At one tuple the decorated row of the bent strip of a transport visit is the transport strip row at the selected input
and output words (`routeProwAt_eq_transportStripRow`), so an entry representing the one represents the other
(`routeRepAt_transportStripRow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Bridge

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

/-- At one tuple the actual rows agree before taking directions. -/
theorem routeProwAt_eq_transportStripRow {laws : (TD.datum f conj).Laws} {M : MoritaLines (TD.datum f conj) laws}
    {hsize : ∀ c, 0 < M.size c} (ML : MultLines M hsize)
    (Y Y' : Word) (N N' : ℕ) (hY : Y' = Y)
    (hN : N' = N) (hF : Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N))
    (hF' : Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y' N'))
    {Nz' qz' : ℕ} (w : SelWord (TD.datum f conj))
    (hw : SelWord.letters w = PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M)
      (dualLetter y)) (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) Y.reverse N
        [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)])

    (su sv : (Fin Nz' → Fin qz') → SelWord (TD.datum f conj)) (z : Fin Nz' → Fin qz')
    (hwz : w = mirSel TD.lo Y ((su z).take Y.length) ++ sv z) (col : Fin M.blocks) :
    ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) 1 w hw col =
        (transportStripRow (lo := stateLoT TD s) (cl := stateCl TD s cur m₀) (tr := stateTrT κ s cur m₀)
          (tp := stateTpT TD H s hTC f conj cur m₀) (tin := stateTpT_input TD H s hTC f conj hcs hm₀)
          (tout := stateTpT_output TD H s hTC f conj hcs hct hm₀) (cupG := stateCupG TD s f conj mate) ML TD.lo Y' N'
          (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y' N' hF') su sv) col z := by
  subst Y' N'
  have hl : SelWord.letters (mirSel TD.lo Y ((su z).take Y.length) ++ sv z) =
      PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
        (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) Y.reverse N
        [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)] := by
    rw [← hwz]
    exact hw
  have key : ∀ (a b : SelWord (TD.datum f conj))
      (ha : SelWord.letters a = PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M)
        (dualLetter y)) (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) Y.reverse N
          [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)])
      (hb : SelWord.letters b = PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M)
        (dualLetter y)) (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) Y.reverse N
          [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]), a = b →
      ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)
          (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) 1 a ha col =
        ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y N)
          (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF) 1 b hb col := by
    intro a b ha hb hab
    subst hab
    rfl
  have hrow := transportStripRow_of (lo := stateLoT TD s) (cl := stateCl TD s cur m₀) (tr := stateTrT κ s cur m₀)
    (tp := stateTpT TD H s hTC f conj cur m₀) (tin := stateTpT_input TD H s hTC f conj hcs hm₀)
    (tout := stateTpT_output TD H s hTC f conj hcs hct hm₀) (cupG := stateCupG TD s f conj mate) ML TD.lo Y N
    (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y N hF') su sv col z hl
  rw [hrow]
  exact key _ _ _ _ hwz

/-- The pointwise representation required by the direction of the rule. -/
theorem routeRepAt_transportStripRow {laws : (TD.datum f conj).Laws}
    {M : MoritaLines (TD.datum f conj) laws} {hsize : ∀ c, 0 < M.size c} (ML : MultLines M hsize)
    {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Pt : ProbeTables M hsize Λ val)
    (P' : DecoProgram) (i : ℕ)
    (fb : Bool) {Q' : Letter → Prop} {E : Σ u v, OExpr (TD.datum f conj).signature u v}
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E)
    (hF : Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate
      (pw (eraseDecorated P') i (!fb)).dropLast (lastCur (pw (eraseDecorated P') i (!fb)))))
    (Y' : Word) (N' : ℕ) (hY : Y' = (pw (eraseDecorated P') i (!fb)).dropLast)
    (hN : N' = lastCur (pw (eraseDecorated P') i (!fb)))
    (hF' : Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate Y' N'))

    (Dr : DecoReading (TD.datum f conj))
    (hDs : ∀ g t, ((Dr.selOf g (DecoLetter.dual t)).2 : ℕ) = (Dr.selOf g t).2)
    (hDlo : ∀ x, Dr.lo x = TD.lo x)
    (g : (TD.datum f conj).Perms)
    (m : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
    (hm : m.1 = stateCl TD s cur m₀ (trW (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
      (lastCur (pw (eraseDecorated P') i (!fb)))))
    {Nz' qz' : ℕ} (su sv : (Fin Nz' → Fin qz') → SelWord (TD.datum f conj))
    (z : Fin Nz' → Fin qz')
    (hsu : su z = DecoSel.den P' Dr (.ref i g fb))
    (hsv : sv z = m :: (DecoSel.den P' Dr (.ref i g fb)).dropLast) (col : Fin M.blocks) (e : Pt.Entry)
    (hrep : Pt.Represents e (ML.prow (routeStripNest TD H s hTC f conj hcs hct hm₀ mate
          (pw (eraseDecorated P') i (!fb)).dropLast (lastCur (pw (eraseDecorated P') i (!fb))))
        (routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _ hF) 1
        ((DecoSel.den P' Dr (.ref i g (!fb))).tail ++ m :: (DecoSel.den P' Dr (.ref i g fb)).dropLast)
        (letters_stripSel_route TD H s hTC f conj hcs hct hm₀ mate P' i fb Dr hT hDs hDlo g m
          hm) col)) :
    Pt.Represents e
        (transportStripRow (lo := stateLoT TD s) (cl := stateCl TD s cur m₀) (tr := stateTrT κ s cur m₀)
          (tp := stateTpT TD H s hTC f conj cur m₀) (tin := stateTpT_input TD H s hTC f conj hcs hm₀)
          (tout := stateTpT_output TD H s hTC f conj hcs hct hm₀) (cupG := stateCupG TD s f conj mate) ML TD.lo Y' N'
          (routeStripLab TD H s hTC f conj hcs hct hm₀ mate Y' N' hF') su sv col z) := by
  have hpw := pw_snoc_of_transportNodeT TD H s hTC f conj hcs hct hm₀ mate P' i fb hT

  have hr := routeProwAt_eq_transportStripRow TD H s hTC f conj hcs hct hm₀ mate ML
    (pw (eraseDecorated P') i (!fb)).dropLast Y' (lastCur (pw (eraseDecorated P') i (!fb))) N' hY hN hF hF'
    ((DecoSel.den P' Dr (.ref i g (!fb))).tail ++ m ::
      (DecoSel.den P' Dr (.ref i g fb)).dropLast)
    (letters_stripSel_route TD H s hTC f conj hcs hct hm₀ mate P' i fb Dr hT hDs hDlo g
      m hm)
    su sv z (by
      rw [hsu, hsv, den_tail_eq_mirSel P' Dr TD.lo hDs hDlo i g fb _ _ hpw])
    col

  rw [← hr]
  exact hrep

end Bridge

end SymPlGH.Record.Direct
