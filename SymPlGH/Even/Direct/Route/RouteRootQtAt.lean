module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLeafParts
public import SymPlGH.Even.Direct.Route.RouteTermSegRoot
public import SymPlGH.Even.Direct.RouteWalk.Notation

/-!
# The condition of the walk at every node of a text of the route from its root

Lemma 14.37, read in the labelled frame of Sections 13 and 14.

At a tuple of codes of the domain, the condition of the walk at the typed datum (`routeQt`) with the oracle `Or` and
the input oracle `IrB` holds at every node of the text, at the tuple, the offset `0` and the right lift `1`
(`routeRootAt_routeQt`): the conditions from the root (`route_root_at`) outside and inside the island cores both give it
(`NodesFitB.to_nodes_fit`). This is the condition at the mapped root from which the strip coupons of the reached word
subdivisions satisfy `routeQt` (`table_of_reached_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Instance

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} [StarRing L.K]
  (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws)
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d)
  (hrL : ∀ a, readers a ≤ d) (M : MoritaLines (C.datum f conj) laws)
  (hd₀ : ∀ a, C₀.lo (dualLetter a) = (C₀.datum f conj).dual (C₀.lo a)) (rail : Letter → Bool)
  (table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)))
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (closeL : ℕ → Bool)
  (tl : Letter → Equiv.Perm V → Letter) (loT : Letter → Fin (C.datum f conj).letters)
  (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  (hreaders₀ : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) =
    (C₀.datum f conj).readerCount a)
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (P : DecoProgram) (c : CExpr (C₀.datum f conj).signature) (mk : StartMarks)
  (Tm : List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (Ws Wo : List GroupWordNode)
  (wp : CExpr (C₀.datum f conj).signature → List ℕ) (D₀ : List (Fin d) → DecoReading (C₀.datum f conj))
  (I : (routeLiftedU C f conj s C₀).CouponImage (routeMat C₀ f conj))
  (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
    SelWord (C.datum f conj))
  (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ)
  (Ir : List (Fin d) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
  (Or : List (Fin d) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
  (IrB : List (Fin d) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
  {Bm : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K} {Tr : ReplayTable L.K}
  {NT : NodeTables (C₀.datum f conj).signature} {states : Set MacroState}
  (D : RouteIslandC C₀ C f conj s laws Bm M rail table₀ Tr NT states)
  (Qw : CExpr (C₀.datum f conj).signature → SelWord (C.datum f conj) → Prop)
  {coreL : ℕ → Bool}

open scoped Notation.XE Notation.TT Notation.PTX Notation.DTX Notation.RDX Notation.ORX

/-- **The condition of the walk holds at every node of the text from its root** (Lemma 14.37;
`route_root_at`): at a tuple of codes of the domain, the condition of the walk at the typed datum with the oracle `Or`
and the input oracle `IrB` holds at every node of the text, at the tuple, the offset `0` and the right lift `1`. -/
theorem routeRootAt_routeQt (hOr : ∀ Y k, k < nWord c → Or Y k = (ORX Y) k)
    (hIr : ∀ Y k, k < nWord c → ∀ i g fb, Ir Y k = .ref i g fb → IrB Y k = .ref i g fb)
    (hwb : ∀ g : CExpr (C₀.datum f conj).signature, IsWordNode g → ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars XE (eraseDecorated P) g = some (E, ps) → ∀ q ∈ wp g, q < Expr.arity E.2.2)
    (hroot : ∀ Y, (RDX Y) → ∃ (e₀ : OExpr (C₀.datum f conj).signature [] []) (ps : List ℕ),
      CExpr.expandVars XE (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps) ∧
      ∃ ℓ : Expr.Labels (C.datum f conj).Perms readers e₀,
        (C.datum f conj).LiftConsistentNode laws (TT).dim (TT).σ ((TT).passage laws) (routeMat C₀ f conj) A act readers
          1 e₀ ℓ ∧ Agrees code hrL e₀ ℓ ps Y ∧
        Agrees code hrL e₀ ℓ (wordCoords (eraseDecorated P) XE wp c)
          (oracleTurns hrd (decoAlg PTX (DTX Y)) (ORX Y) c 0))
    (hfit : ∀ Y, (RDX Y) → OracleFits wp (decoAlg PTX (DTX Y)) (ORX Y)
      (fun g (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms) => Qw g (DecoSel.den PTX (DTX Y) σ)) c 0)
    (hO : ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := C₀.datum f conj) TT PTX (DTX Y) C₀.lo hd₀ rail table₀
      (eraseDecorated P) trLabel loT tl (ORX Y) (Ir Y) 1 c 0)
    (hQs : ∀ Y, (RDX Y) → RouteStripFits D (eraseDecorated P) trLabel PTX (DTX Y) (ORX Y) hd₀ c)
    (hcore : CExpr.CoreTablesIn coreL (isIslandC closeL) c) (hsc : ∀ l, D.stripL l = true → coreL l = true)
    (Y : List (Fin d)) (hY : RDX Y) :
    NodesFit (EvenProg.outPC TT XE (eraseDecorated P))
      (routeQt (R₀ := C₀.datum f conj) TT readers act PTX (DTX Y) C₀.lo hd₀ rail table₀ (eraseDecorated P) trLabel hrd
        code A loT tl hrL wp (laws := laws) (mat := routeMat C₀ f conj) (Or Y) (IrB Y)) c Y 0 1 :=
  NodesFitB.to_nodes_fit (EvenProg.outPC TT XE (eraseDecorated P)) (isIslandC closeL) (fun _ _ _ _ h => h.1.1.1)
    (fun _ _ _ _ h => h.1.1) c Y 0 1
    (route_root_at C f conj s laws C₀ A act readers hreaders code hrd hrL M hd₀ rail table₀ closeL tl loT un hcount
      hreaders₀ hτ P c mk Tm Ws Wo wp D₀ trLabel Ir Or IrB D Qw hOr hIr hwb hroot hfit hO hQs hcore hsc Y hY)

end Instance

end SymPlGH.Record.Direct
