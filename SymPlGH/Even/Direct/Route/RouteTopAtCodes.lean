module

public import SymPlGH.Even.Direct.TD.TDTopAtP
public import SymPlGH.Even.Direct.Route.RouteRootTopCodes

/-!
# The top label of a subterm at a tuple of code legs, as a program

Lemmas 14.36 and 14.37 (the top labels of the visits, read at a complete assignment), with Theorem 12.10 (the codes
of a tuple of code legs); read in the labelled frame of Lemma 14.24.

Read after the program of the codes of a tuple of code legs, the program of the top label at a token (`tdTopAtP`)
returns the top label of the subterm at the token on its part of the decoded codes at a right lift
(`tdTopAtCodesProgram`, `tdTopAtCodesProgram_run`). At a walk of the route this is the top label of the subterm of the walk on
its part of the codes of the cast tuple (`routeTopAt_run`). Coded by `enc`, it is the label of a descriptor of a top
label at a word subdivision, read at the root token of the tensor product of the child and the right outer identity,
two tokens before the root of the subdivision (`tauQP`, `tauQP_run`, `routeTau_lab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL SubAt)

section Top


variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (act : H → RT.Perms → RT.Perms) {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀) {q : ℕ} (CL : RecordCodeLegs RT laws q)
  (KDP : Program I (List (Fin (RT.letters + 1))) eI (kindListBits RT.letters))

/-- **The top label of the subterm at a token at a right lift, at a tuple of code legs, as a program**: the program of
the top label at a token (`tdTopAtP`) at the codes of the tuple (`routeCodesProgram`). -/
def tdTopAtCodesProgram : Program ((I × List (Fin q)) × (ℕ × H)) RT.Perms
    (prodBitEncoding (prodBitEncoding eI (listBitEncoding (finBitEncoding q))) (prodBitEncoding NB (liftBits H)))
    EvenProg.permsBits :=
  (tdTopAtP Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀).comp
    ((((projectFirst _ _).comp (projectFirst _ _)).fanout ((routeCodesProgram CL code KDP).comp (projectFirst _ _))).fanout
      (projectSecond _ _))

/-- **The program of the top label at a token at a tuple of code legs returns the top label of the subterm there on
its part of the decoded codes at the lift**, when `KDP` lists the kinds of the variables and `envInP` reads the
expression and the decorated program of the input at the decoded codes. -/
theorem tdTopAtCodesProgram_run (x : I) {m : ℕ} (κ : Fin m → Fin (RT.letters + 1)) (hKD : KDP.run x = List.ofFn κ)
    (t : Fin (∑ j, CL.kindWidth (κ j)) → Fin q) (c : CExpr R₀.signature) (P₀ : DecoProgram)
    (b : EvenProg.TDBase Tb Gl)
    (henv : envInP.run (x, List.ofFn (tupleBlockCode CL code κ t)) =
      (((c, P₀), List.ofFn (tupleBlockCode CL code κ t)), b)) {s : CExpr R₀.signature} {q' v : ℕ}
    (hs : SubAt c 0 0 s q' v) (ρ : H) :
    (tdTopAtCodesProgram Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ CL KDP).run
        ((x, List.ofFn t), (EvenProg.rootAt q' s, ρ)) =
      topCL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) s
        ((List.ofFn (tupleBlockCode CL code κ t)).drop v) ρ := by
  rw [tdTopAtCodesProgram, Program.comp_run, Program.fanout_run, Program.fanout_run, Program.comp_run, Program.comp_run,
    projectFirst_run, projectFirst_run, projectSecond_run, routeCodesProgram_run_blocks CL code KDP x κ hKD t]
  exact tdTopAtProgram_run Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ x _ c P₀ b henv hs ρ

end Top

section Route


attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws} {q : ℕ}
  {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (C₀.datum f conj).letters → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a}
  {hq : (C.datum f conj).slotWidth ≤ q} {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d}
  {hrd : ∀ a, (C.datum f conj).readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {M : MoritaLines (C.datum f conj) laws}
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  {X : CompressedExpansion (C₀.datum f conj).signature} {Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj)}
  {Φ : Finset (C.datum f conj).sorts} {words : List GroupWordNode} {op : Fin q → Fin q → Fin q → Fin q}
  {hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op}
  {couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers}
  {carries : Fin (C₀.datum f conj).signature.coupons → Bool} {island : CExpr (C₀.datum f conj).signature → Bool}
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)
  {lawsE : (C.datum f conj).Laws} {ME : MoritaLines (C.datum f conj) lawsE} {hsizeE : ∀ b, 0 < ME.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables ME hsizeE Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  {eI : BitEncoding Context}
  (envInP : Program (Context × List (Fin d))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj)
      (d := d)))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ}
  (code₀ : (C₀.datum f conj).Perms ↪ Fin d₀)
  (KDP : Program Context (List (Fin ((C.datum f conj).letters + 1))) eI (kindListBits (C.datum f conj).letters))

/-- **The top label of a subterm of a walk of the route at the codes of the cast tuple is read by the program**
(Lemma 14.36), at every tuple of the record, under the hypotheses of `routeTop_run`. -/
theorem routeTopAt_run
    (hKD : ∀ x, KDP.run x = List.ofFn fun j => ((routeLiftedU C f conj s C₀).liftKindAt 1 (RW x).e₀
      (CExpr.selectOf X (RW x).ws (RW x).hE j)).kindIndex)
    (hcz : ∀ x z, (RW x).cz z = tupleBlockCode (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code
      (fun j => ((routeLiftedU C f conj s C₀).liftKindAt 1 (RW x).e₀
        (CExpr.selectOf X (RW x).ws (RW x).hE j)).kindIndex) z)
    (henvY : ∀ x y, ∃ (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl),
      envInP.run (x, y) = ((((RW x).c, P₀), y), b) ∧ eraseDecorated P₀ = (RW x).ws)
    (hin : ∀ x, (RW x).inProgram = EvenProg.inPC (routeLiftedU C f conj s C₀) X (RW x).ws)
    (hout : ∀ x, (RW x).outP = EvenProg.outPC (routeLiftedU C f conj s C₀) X (RW x).ws)
    (x : Context) (a : Fin (arity x) → Fin q) {u : CExpr (C₀.datum f conj).signature} {q' v : ℕ}
    (hs : SubAt (RW x).c 0 0 u q' v) (ρ : Equiv.Perm V) :
    (tdTopAtCodesProgram Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) act eI envInP X letterP
        letter_run code code₀ (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) KDP).run
        ((x, List.ofFn a), (EvenProg.rootAt q' u, ρ)) =
      topCL code act (RW x).inProgram (RW x).outP u
        ((List.ofFn ((RW x).cz (routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words
          op hop couponOutL carries island arity RW harity x a))).drop v) ρ := by
  obtain ⟨P₀, b, he, hws⟩ := henvY x (List.ofFn ((RW x).cz (routeCast C f conj s laws C₀ A act readers hreaders hq code
    hrd hrL M τ X Asel Φ words op hop couponOutL carries island arity RW harity x a)))
  rw [hcz] at he ⊢
  have key := tdTopAtCodesProgram_run Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) act eI
    envInP X letterP letter_run code code₀ (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) KDP x
    (fun j => ((routeLiftedU C f conj s C₀).liftKindAt 1 (RW x).e₀ (CExpr.selectOf X (RW x).ws (RW x).hE j)).kindIndex)
    (hKD x) (routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
      carries island arity RW harity x a) (RW x).c P₀ b he hs ρ
  rw [hws] at key
  rw [hin, hout, List.ofFn_congr (harity x) a]
  exact key

variable {r : ℕ} (enc : (C.datum f conj).Perms → Fin r)

/-- **The label of a descriptor of a top label**: the code of the top label of the subterm two tokens before its
token, at its right lift, on the codes of the tuple. -/
def tauLab (x : Context) (dsc : ℕ × ℕ × Equiv.Perm V) (a : Fin (arity x) → Fin q) : Fin r :=
  enc ((tdTopAtCodesProgram Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) act eI envInP X letterP
    letter_run code code₀ (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) KDP).run
    ((x, List.ofFn a), (dsc.2.1 - 2, dsc.2.2)))

/-- **The query of the labels of the descriptors of the top labels, as a program.** -/
def tauQP : Program ((Context × (ℕ × ℕ × Equiv.Perm V)) × List (Fin q)) (Fin r)
    (prodBitEncoding (prodBitEncoding eI (prodBitEncoding NB (prodBitEncoding NB (liftBits (Equiv.Perm V)))))
      (listBitEncoding (finBitEncoding q)))
    (finBitEncoding r) :=
  let J := prodBitEncoding (prodBitEncoding eI (prodBitEncoding NB (prodBitEncoding NB (liftBits (Equiv.Perm V)))))
    (listBitEncoding (finBitEncoding q))
  let xP : Program ((Context × (ℕ × ℕ × Equiv.Perm V)) × List (Fin q)) Context J eI :=
    (projectFirst _ _).comp (projectFirst _ _)
  let dP : Program ((Context × (ℕ × ℕ × Equiv.Perm V)) × List (Fin q)) (ℕ × ℕ × Equiv.Perm V) J
    (prodBitEncoding NB (prodBitEncoding NB (liftBits (Equiv.Perm V)))) := (projectSecond _ _).comp (projectFirst _ _)
  let aP : Program ((Context × (ℕ × ℕ × Equiv.Perm V)) × List (Fin q)) (List (Fin q)) J
    (listBitEncoding (finBitEncoding q)) := projectSecond _ _
  let tP : Program ((Context × (ℕ × ℕ × Equiv.Perm V)) × List (Fin q)) ℕ J NB :=
    EvenProg.subP ((projectFirst _ _).comp ((projectSecond _ _).comp dP)) (constant _ NB 2)
  let ρP : Program ((Context × (ℕ × ℕ × Equiv.Perm V)) × List (Fin q)) (Equiv.Perm V) J (liftBits (Equiv.Perm V)) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp dP)
  (ofFiniteDomain EvenProg.permsBits (finBitEncoding r) enc).comp
    ((tdTopAtCodesProgram Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) act eI envInP X letterP
      letter_run code code₀ (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) KDP).comp
      ((xP.fanout aP).fanout (tP.fanout ρP)))

/-- **The query reads the labels of the descriptors of the top labels** (the premise `topRead` of `withTops`). -/
theorem tauQP_run (x : Context) (dsc : ℕ × ℕ × Equiv.Perm V) (a : Fin (arity x) → Fin q) :
    (tauQP (laws := laws) (s := s) (act := act) (hq := hq) (code := code) Tb LB Gl envInP letterP letter_run
      code₀ KDP enc).run ((x, dsc), List.ofFn a) =
      tauLab (laws := laws) (s := s) (act := act) (hq := hq) (code := code) arity Tb LB Gl envInP letterP letter_run
        code₀ KDP enc x dsc a := by
  simp only [tauQP, tauLab, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    EvenProg.subP_run, constant_run, ofFiniteDomain_run]

end Route

end SymPlGH.Record.Direct
