module

public import SymPlGH.Even.Direct.Route.RouteTermTabs
public import SymPlGH.Even.Direct.Route.RouteLegTDAlg
public import SymPlGH.Even.Direct.TD.TDVisitOut
public import SymPlGH.Even.Direct.TermPar4ReliftAlg
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal

/-!
# The term tables at the walk of a text of the route

Lemmas 14.36 and 14.37, at the typed datum, read in the labelled frame of
Lemmas 14.24 and 14.35.

The walk of the text at a context is the walk at the typed datum (`RouteLegTD`). Read on the tuples of the record
through the cast of their coordinates, its selection algebras are the typed terms of the walk keeping four terms keyed
jointly at the readings of the tuples (`routeTermAlg`, `routeAL_termAlg`), and the selections of these terms are the
selections of the walk at the typed datum (`routeTerm_tm_cast`). So at the token of the root of every leaf reached from
the root, the program of the data of a word node (`termVisP`) returns the right lift, the input selection and the
output of the leaf (`routeTerm_visW`), and the program of the tokens of the leaves (`tdWordTokP`) is true only there
(`routeTerm_visTok`); with the facts of the walk at four tuples of the domain, the inputs of the nodes reached have the
letters of their input words (`routeTerm_let`). These are the hypotheses `hvisW`, `hvisTok` and `hlet` of the term
tables at the walk of the text (`routeTermTab_visit_in`, `routeTermTab_visit_out`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

section Recast

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type}
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type}

/-- **Equal output handles at equal selection algebras return equal outputs on equal inputs.** -/
theorem houtL_heq_apply {AL₁ AL₂ : Z → LiftSelAlg n readers R.Perms H mv} (h : AL₁ = AL₂)
    {F₁ : (z : Z) → SymPlGH.Record.Direct.CExpr S → List (Fin d) → ℕ → H → (AL₁ z).Sel → (AL₁ z).Sel}
    {F₂ : (z : Z) → SymPlGH.Record.Direct.CExpr S → List (Fin d) → ℕ → H → (AL₂ z).Sel → (AL₂ z).Sel}
    (hF : HEq F₁ F₂) (z : Z) (c : SymPlGH.Record.Direct.CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H)
    {σ₁ : (AL₁ z).Sel} {σ₂ : (AL₂ z).Sel} (hσ : HEq σ₁ σ₂) : HEq (F₁ z c y off ρ σ₁) (F₂ z c y off ρ σ₂) := by
  subst h
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hσ
  rfl

/-- The input selection of a node read at an equal selection algebra is its input selection. -/
theorem RowVisit.recastAL_σ_heq {AL₁ AL₂ : Z → LiftSelAlg n readers R.Perms H mv} (h : AL₁ = AL₂)
    (v : RowVisit S H Z (fun z => (AL₁ z).Sel) d) (z : Z) : HEq ((v.recastAL h).σ z) (v.σ z) :=
  cast_heq _ _

end Recast

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WRes wgRsBits NoDupRef)

section Route

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)

set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔇" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity x

variable {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {lawsT : (C.datum f conj).Laws}
  {MT : MoritaLines (C.datum f conj) lawsT} {hsizeT : ∀ b, 0 < MT.size b} (Tb : EvenTables MT hsizeT Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (leafRP leafOP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (WRes (Fin MT.blocks → Tb.Entry) (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V)) (aToksBits (C.datum f conj) (Equiv.Perm V))))
    (wgRsBits (aToksBits (C.datum f conj) (Equiv.Perm V)) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      (WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))) ×
      List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V)))) (Fin MT.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (prodBitEncoding (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V))
        (aToksBits (C.datum f conj) (Equiv.Perm V))) (aToksBits (C.datum f conj) (Equiv.Perm V)))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (bits : BitEncoding Context)
  (envInP : Program (Context × List (Fin d))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding bits (listBitEncoding (finBitEncoding d)))
    (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj) (d := d)))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ}
  (code₀ : (C₀.datum f conj).Perms ↪ Fin d₀) (Cw ew : ℕ)

variable (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)

set_option hygiene false in
/-- The walk at the typed datum at every context. -/
local notation "𝕋𝔇" => ∀ x, RouteLegTD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island RW Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run
  code₀ Cw ew hunlo hS hτ x

set_option hygiene false in
/-- The selection algebras of the walk of the text at a context are those of the walk at the typed datum. -/
local notation "𝕙" x => funext (RouteLegTD.hAL (TD x))

variable (tl : Letter → Equiv.Perm V → Letter) (loT : Letter → Fin (C.datum f conj).letters)
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (st : Context → ℕ × ℕ → Equiv.Perm V × Fin (C₀.datum f conj).letters) (tw : Context → ℕ → Equiv.Perm V)
  (Γ : Context → Subgroup ((C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm V))
  (hop' : TwistOperation ((C.datum f conj).sortFrame hq Finset.univ) op)
  (pv : (x : Context) → RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → ℕ →
    (C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm V)
  (hlo : ∀ y l, loT (tl y l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf y))
  (hdual : ∀ y l, tl (dualLetter y) ((routeLiftedU C f conj s C₀).σ (X.letterOf y) * l) = dualLetter (tl y l))
  (hmate : ∀ y, (routeLiftedU C f conj s C₀).σ (X.letterOf (dualLetter y)) =
    ((routeLiftedU C f conj s C₀).σ (X.letterOf y))⁻¹)
  (hinj : Function.Injective ((C.datum f conj).sortFrame hq Finset.univ).label)

/-- The relifting algebras at equal letters and values are equal. -/
theorem liftSelReliftTD_congr {tl tl' : Letter → Equiv.Perm V → Letter}
    {loT loT' : Letter → Fin (C.datum f conj).letters}
    {hcount hcount' : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a}
    {P₁ : DecoProgram} {D₁ : DecoReading (C₀.datum f conj)} {vz vz' : ℕ → (C.datum f conj).Perms}
    {κ' : ℕ → Equiv.Perm V}
    {hlo : ∀ y l, loT (tl y l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf y)}
    {hlo' : ∀ y l, loT' (tl' y l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf y)}
    {hdual : ∀ y l, tl (dualLetter y) ((routeLiftedU C f conj s C₀).σ (X.letterOf y) * l) = dualLetter (tl y l)}
    {hdual' : ∀ y l, tl' (dualLetter y) ((routeLiftedU C f conj s C₀).σ (X.letterOf y) * l) = dualLetter (tl' y l)}
    (h1 : tl = tl') (h2 : loT = loT') (h3 : vz = vz') :
    liftSelReliftTD X.letterOf tl loT hτ P₁ D₁ un hcount vz κ' hun hunlo hlo hdual hmate hS =
      liftSelReliftTD X.letterOf tl' loT' hτ P₁ D₁ un hcount' vz' κ' hun hunlo hlo' hdual' hmate hS := by
  subst h1 h2 h3
  rfl

/-- **The relifting typed terms of the walk of the text keeping four terms keyed jointly, on the tuples of the record**
(`par4SelAlgRelift`): at the decorated program of the walk at the typed datum, the values `pv` and the readings
`D₀` of the walk at the typed datum at the cast tuples. -/
def routeTermAlg (TD : 𝕋𝔇) (x : Context) :
    Par4SelAlg X.letterOf tl loT hτ (st x) (tw x) (TD x).P₀ (Γ x) hq hop' (fun a => pv x ((𝕔 x) a))
      (fun a => (TD x).D₀ ((𝕔 x) a)) un hcount (TD x).κ hun :=
  par4SelAlgRelift X.letterOf tl loT hτ (st x) (tw x) (TD x).P₀ (Γ x) hq hop' (fun a => pv x ((𝕔 x) a))
    (fun a => (TD x).D₀ ((𝕔 x) a)) un hcount (TD x).κ hun hlo hdual hmate hunlo hinj hS

set_option hygiene false in
/-- The typed terms of the walk of the text at a context. -/
local notation "𝒯" x => routeTermAlg C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP
  letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD x

/-- **The selection algebras of the walk of the text at the cast tuples are those of the typed terms**
(`routeTermAlg`), where the typed program and the readings of the walk at the typed datum are read with the letters
`tl`, `loT` and the values the left parts of `pv`. -/
theorem routeAL_termAlg (TD : 𝕋𝔇) (htl : ∀ x, (TD x).tl = tl) (hloT : ∀ x, (TD x).loT = loT)
    (hvals : ∀ x z, (TD x).vals z = fun h => (pv x z h).left) (x : Context) :
    (𝔸 x) = fun a => ((𝒯 x)).A a := by
  funext a
  refine ((TD x).hAL _).trans ?_
  unfold routeTermAlg
  rw [par4SelAlg_relift_A]
  exact liftSelReliftTD_congr (h1 := htl x) (h2 := hloT x) (h3 := hvals x _) ..

/-- **The term of a selection of the walk at the typed datum is the selection** (`routeTermAlg` represents a selection
by its term): the cast of a selection of the walk of the text to the typed terms and to the walk at the typed datum
have the same term. -/
theorem routeTerm_tm_cast (TD : 𝕋𝔇) (x : Context) (a : Fin (arity x) → Fin q) {σ : (((𝒯 x)).A a).Sel}
    {σT : (liftSelReliftTD X.letterOf (TD x).tl (TD x).loT hτ (TD x).P₀ ((TD x).D₀ ((𝕔 x) a)) un (TD x).hcount
      ((TD x).vals ((𝕔 x) a)) (TD x).κ hun hunlo (TD x).hlo (TD x).hdual (TD x).hmate hS).Sel} (h : HEq σ σT) :
    ((𝒯 x)).tm a σ = σT.1 := by
  obtain rfl := eq_of_heq h
  rfl

set_option hygiene false in
/-- The selection algebras of the walk of the text at the cast tuples are those of the typed terms. -/
local notation "𝕒" x => routeAL_termAlg C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP
  letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD htl hloT hvals x

set_option maxHeartbeats 400000 in
/-- **At the token of the root of a leaf reached from the root, the program of the data of a word node returns the
right lift, the input selection and the output of the leaf** (Lemmas 14.36 and 14.37; the hypothesis `hvisW` of the term
tables): the node, read at the walk of the text (`RowVisitsAt.recastAL`), on the tuples of the text
(`RowVisitsAt.exists_comap`) and at the walk at the typed datum, is a node of the walk at the lifts at the codes of the
tuple, where `termVisP_run_visit` reads its data; the table of the environment is the table of the permutations of the
words of the program (`envLP_run`). -/
theorem routeTerm_visW (TD : 𝕋𝔇) (htl : ∀ x, (TD x).tl = tl) (hloT : ∀ x, (TD x).loT = loT)
    (hvals : ∀ x z, (TD x).vals z = fun h => (pv x z h).left)
    (yP : Program (Context × List (Fin q)) (Context × List (Fin d))
      (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (prodBitEncoding bits (listBitEncoding (finBitEncoding
          d))))
    (hyP : ∀ x a, (𝔇 x) a → yP.run (x, List.ofFn a) = (x, List.ofFn ((RW x).cz ((𝕔 x) a))))
    (tabP : Program Context (List (Equiv.Perm V × Equiv.Perm V)) bits (liftTableBits (Equiv.Perm V)))
    (htabP : ∀ x, tabP.run x = wordPermTable (routeLiftedU C f conj s C₀) X (RW x).ws)
    (HoutL : (x : Context) → (a : Fin (arity x) → Fin q) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ →
      Equiv.Perm V → (((𝒯 x)).A a).Sel → (((𝒯 x)).A a).Sel)
    (hH : ∀ x, HEq (ℍ x) (HoutL x)) (x : Context)
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun a => (((𝒯 x)).A a).Sel) d)
    (q' : ℕ) (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (fun a => ((𝒯 x)).A a) (HoutL x) carries island
      ((ℝ x).recastAL (𝕒 x)) v q') (hleaf : IsLeafC v.node) (a : Fin (arity x) → Fin q) (ha : (𝔇 x) a) :
    (termVisP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers hreaders un hun act
        leafRP
      leafOP islandColP islandTokProgram carries bits envInP X letterP letter_run code code₀ (moveRtProgram (routeLiftedU C f conj
        s C₀) readers hreaders un hun act) yP Cw ew).run
        ((x, List.ofFn a), EvenProg.rootAt q' v.node) =
      (v.ρ, encTyped (routeLiftedU C f conj s C₀) un (tabP.run x) (((𝒯 x)).tm a (v.σ a)),
        encTyped (routeLiftedU C f conj s C₀) un (tabP.run x)
          (((𝒯 x)).tm a (HoutL x a v.node (v.y a) v.off v.ρ (v.σ a)))) := by
  have h₁ := RowVisitsAt.recastAL (𝕒 x).symm (hH x).symm rfl rfl rfl hv
  rw [RowVisit.recastAL_symm] at h₁
  obtain ⟨v₁, hv₁, hv₁e⟩ := RowVisitsAt.exists_comap (𝕔 x) h₁
  have hve : v = (v₁.comap (𝕔 x)).recastAL (𝕒 x) := by
    rw [← hv₁e]
    exact (RowVisit.recastAL_symm (𝕒 x).symm v).symm
  subst hve
  have hv₂ := RowVisitsAt.recastAL (𝕙 x) (TD x).hHoutL (TD x).hinP (TD x).houtP (TD x).hws hv₁
  have F := (TD x).frames ((𝕔 x) a) ha
  have hF := termVisP_run_visit_alg Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers
    hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X letterP letter_run code code₀
    (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act)
    (fun z => liftSelReliftTD X.letterOf (TD x).tl (TD x).loT hτ (TD x).P₀ ((TD x).D₀ z) un (TD x).hcount
      ((TD x).vals z) (TD x).κ hun hunlo (TD x).hlo (TD x).hdual (TD x).hmate hS) (fun _ σ => σ.1) yP (fun _ => rfl)
        F.K0 F.K1
      Cw ew x _ _ _ _ F.henv F.hy F.e F.he ((𝕔 x) a) (TD x).HoutL F.HL
    island F.hisl F.C F.C' F.lv F.ops F.so F.hfl F.hCw F.hew F.hLW F.hJB F.hKn F.hact1 F.hact' F.hmv₀ F.hone
    ((RW x).root.recastAL (𝕙 x)) rfl
    (TD x).hoff₀ rfl rfl (RowVisit.recastAL_lit (𝕙 x) _ _ ((TD x).hσ₀ _)) hv₂ hleaf x (List.ofFn a) (hyP x a ha)
  have hte : F.e.2.1.2 = wordPermTable (routeLiftedU C f conj s C₀) X (eraseDecorated (TD x).P₀) := by
    rw [← F.he, EvenProg.envLP_run]
  have htab : F.e.2.1.2 = tabP.run x := hte.trans (by rw [htabP x, (TD x).hws])
  have hσ : HEq (((v₁.comap (𝕔 x)).recastAL (𝕒 x)).σ a) ((v₁.recastAL (𝕙 x)).σ ((𝕔 x) a)) :=
    (RowVisit.recastAL_σ_heq (𝕒 x) (v₁.comap (𝕔 x)) a).trans (RowVisit.recastAL_σ_heq (𝕙 x) v₁ ((𝕔 x) a)).symm
  have hout : HEq (HoutL x a ((v₁.comap (𝕔 x)).recastAL (𝕒 x)).node (((v₁.comap (𝕔 x)).recastAL (𝕒 x)).y a)
      ((v₁.comap (𝕔 x)).recastAL (𝕒 x)).off ((v₁.comap (𝕔 x)).recastAL (𝕒 x)).ρ
      (((v₁.comap (𝕔 x)).recastAL (𝕒 x)).σ a))
      ((TD x).HoutL ((𝕔 x) a) (v₁.recastAL (𝕙 x)).node ((v₁.recastAL (𝕙 x)).y ((𝕔 x) a)) (v₁.recastAL (𝕙 x)).off
        (v₁.recastAL (𝕙 x)).ρ ((v₁.recastAL (𝕙 x)).σ ((𝕔 x) a))) :=
    (houtL_heq_apply (𝕒 x) (hH x) a v₁.node (v₁.y ((𝕔 x) a)) v₁.off v₁.ρ
      (RowVisit.recastAL_σ_heq (𝕒 x) (v₁.comap (𝕔 x)) a).symm).symm.trans
      (houtL_heq_apply (𝕙 x) (TD x).hHoutL ((𝕔 x) a) v₁.node (v₁.y ((𝕔 x) a)) v₁.off v₁.ρ
        (RowVisit.recastAL_σ_heq (𝕙 x) v₁ ((𝕔 x) a)).symm)
  rw [htab] at hF
  refine hF.trans ?_
  rw [routeTerm_tm_cast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
      carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run
      code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD x a hσ,
    routeTerm_tm_cast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
      carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run
      code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD x a hout]
  rfl

/-- **The program of the tokens of the leaves is true only at the tokens of the roots of the leaves reached from the
root** (Lemma 14.36; the hypothesis `hvisTok` of the term tables): read by `tdWordTokP` at the codes of a reference
tuple
of the domain, a token where it is true is the root of a leaf reached by the walk at the typed datum
(`tdWordTokP_visit`), read back at the walk of the text (`RowVisitsAt.recastAL`, `RowVisit.recastAL_symm`), on the
tuples of the record (`RowVisitsAt.comap`) and at the typed terms. -/
theorem routeTerm_visTok (TD : 𝕋𝔇) (htl : ∀ x, (TD x).tl = tl) (hloT : ∀ x, (TD x).loT = loT)
    (hvals : ∀ x z, (TD x).vals z = fun h => (pv x z h).left)
    (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB) (z₀ : (x : Context) → Fin (arity x) → Fin q)
    (hD0 : ∀ x, (𝔇 x) (z₀ x))
    (hwordP : ∀ x p, wordP.run (x, p) = (tdWordTokP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d
      (routeLiftedU C f conj s C₀) readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X
      letterP letter_run code code₀ (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) Cw ew).run ((x,
        List.ofFn ((RW x).cz ((𝕔 x) (z₀ x)))), p))
    (HoutL : (x : Context) → (a : Fin (arity x) → Fin q) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ →
      Equiv.Perm V → (((𝒯 x)).A a).Sel → (((𝒯 x)).A a).Sel)
    (hH : ∀ x, HEq (ℍ x) (HoutL x)) (x : Context) (p : ℕ) (hw : wordP.run (x, p) = true) :
    ∃ (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q)
        (fun a => (((𝒯 x)).A a).Sel) d) (q' : ℕ),
      RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (fun a => ((𝒯 x)).A a) (HoutL x) carries island
        ((ℝ x).recastAL (𝕒 x)) v q' ∧ IsLeafC v.node ∧ p = EvenProg.rootAt q' v.node := by
  have F := (TD x).frames ((𝕔 x) (z₀ x)) (hD0 x)
  obtain ⟨v₂, k, hv₂, hleaf, hp⟩ := tdWordTokP_visit_alg Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d
    (routeLiftedU C f conj s C₀) readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X
    letterP letter_run code code₀ (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act)
    (fun z => liftSelReliftTD X.letterOf (TD x).tl (TD x).loT hτ (TD x).P₀ ((TD x).D₀ z) un (TD x).hcount
      ((TD x).vals z) (TD x).κ hun hunlo (TD x).hlo (TD x).hdual (TD x).hmate hS) (fun _ σ => σ.1)
    (fun _ => rfl) F.K0 F.K1 Cw ew x _ _ _ _ F.henv F.hy F.e
    F.he ((𝕔 x) (z₀ x)) (TD x).HoutL F.HL island F.hisl F.C F.C' F.lv F.ops F.so F.hfl F.hCw F.hew F.hLW F.hJB F.hKn
    F.hact1 F.hact' F.hmv₀ F.hone ((RW x).root.recastAL (𝕙 x)) rfl (TD x).hoff₀ rfl rfl (RowVisit.recastAL_lit (𝕙 x) _
      _ ((TD x).hσ₀ _))
    ((hwordP x p).symm.trans hw)
  have h₁ := RowVisitsAt.recastAL (𝕙 x).symm (TD x).hHoutL.symm (TD x).hinP.symm (TD x).houtP.symm (TD x).hws.symm hv₂
  rw [RowVisit.recastAL_symm] at h₁
  exact ⟨_, k, RowVisitsAt.recastAL (𝕒 x) (hH x) rfl rfl rfl (RowVisitsAt.comap (𝕔 x) h₁), hleaf, hp⟩

/-! ## The term tables at the walk of the text -/

variable (TD : 𝕋𝔇) (htl : ∀ x, (TD x).tl = tl) (hloT : ∀ x, (TD x).loT = loT)
  (hvals : ∀ x z, (TD x).vals z = fun h => (pv x z h).left)
  (yP : Program (Context × List (Fin q)) (Context × List (Fin d))
    (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) (prodBitEncoding bits (listBitEncoding (finBitEncoding
        d))))
  (hyP : ∀ x a, (𝔇 x) a → yP.run (x, List.ofFn a) = (x, List.ofFn ((RW x).cz ((𝕔 x) a))))
  (tabP : Program Context (List (Equiv.Perm V × Equiv.Perm V)) bits (liftTableBits (Equiv.Perm V)))
  (htabP : ∀ x, tabP.run x = wordPermTable (routeLiftedU C f conj s C₀) X (RW x).ws)

set_option hygiene false in
/-- The program of the data of a word node at the walk at the typed datum. -/
local notation "𝕍" => termVisP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers hreaders
  un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X letterP letter_run code code₀ (moveRtProgram
    (routeLiftedU C f conj s C₀) readers hreaders un hun act) yP Cw ew

variable {r : ℕ} (hpos : ∀ a, 0 < readers a)
  (hsd : ∀ y, (C.datum f conj).letterSort (loT (dualLetter y)) = (C.datum f conj).letterSort (loT y))
  (hκ : ∀ x i u, TypesNode (routeLiftedU C f conj s C₀) X.letterOf (st x) (tw x) (TD x).P₀ i u →
    TypesNode (routeLiftedU C f conj s C₀) X.letterOf (st x) (tw x) (TD x).P₀ i ((TD x).κ i))
  (hleafU : ∀ x (c : CExpr (C₀.datum f conj).signature), IsLeafC c → (∀ k, c ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}, CExpr.expandVars X (RW x).ws c = some (E, qs) →
      wordPerm (routeLiftedU C f conj s C₀).σ E.1 = wordPerm (routeLiftedU C f conj s C₀).σ E.2.1)

variable (lensP : Program Context (List ℕ) bits (listBitEncoding NB))
  (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
  (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (z0P : Program Context (List (Fin q)) bits (listBitEncoding (finBitEncoding q)))
  (slotVal : (Σ a : Fin (C.datum f conj).letters, Fin ((C.datum f conj).readerCount a)) → Fin r)
  (memLabProgram : Program (Context × (((ℕ × Bool) × (Equiv.Perm V)) × ((C.datum f conj).Perms × (Equiv.Perm V)))) (Fin r)
    (prodBitEncoding bits (memDataBits (C.datum f conj) (Equiv.Perm V))) (finBitEncoding r))
  (refVals : List (Fin r)) (dflt : Fin r)

variable (htab : ∀ x z, TabReads (routeLiftedU C f conj s C₀) un (typedDecoProgram (routeLiftedU C f conj s C₀)
    X.letterOf tl (TD x).P₀)
    (tdReading ((TD x).D₀ ((𝕔 x) z)) loT un hcount (fun h => (pv x ((𝕔 x) z) h).left) (TD x).P₀ act (TD x).κ) (tabP.run
        x))
  (hlens : ∀ x a, (lensP.run x).getD a 0 = (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (TD x).P₀).len
      a)
  (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length)
  (z₀ : (x : Context) → Fin (arity x) → Fin q) (hz0 : ∀ x, z0P.run x = List.ofFn (z₀ x))
  (hD0 : ∀ x, (𝔇 x) (z₀ x))

variable (pairVal : (C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] (Equiv.Perm V) → Fin r) (gs : List ((C.datum f
    conj).Perms ⋊[actHom hτ.act hτ.mul] (Equiv.Perm V)))
  (W K FL RS : LabelSegment bits q r arity)
  (hmemP : ∀ x d, memLabProgram.run (x, d) = memLabOf X.letterOf tl loT hτ (st x) (tw x) (TD x).P₀ (Γ x) gs pairVal d)

variable {lawsV : (C.datum f conj).Laws} {MV : MoritaLines (C.datum f conj) lawsV}
  (hlineE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData arity x,
    TermNodeFacts X.letterOf tl loT hτ un hcount hun arity st tw (fun x => (TD x).P₀) Γ hq hop' (fun x a => pv x ((𝕔 x)
        a)) (fun x a => (TD x).D₀ ((𝕔 x) a)) (fun x => (TD x).κ) (fun x => 𝔇 x) 𝕍 tabP x p nd →
      ∀ a ∈ nd.E.1 ++ nd.E.2.1, ∀ l, MV.isLine ((routeLiftedU C f conj s C₀).lo l a))
  (hsortE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData arity x,
    TermNodeFacts X.letterOf tl loT hτ un hcount hun arity st tw (fun x => (TD x).P₀) Γ hq hop' (fun x a => pv x ((𝕔 x)
        a)) (fun x a => (TD x).D₀ ((𝕔 x) a)) (fun x => (TD x).κ) (fun x => 𝔇 x) 𝕍 tabP x p nd →
      (∀ r ∈ (nd.σin (z₀ x)).refs,
          TabNodeSorts (routeLiftedU C f conj s C₀) X.letterOf (st x) (TD x).P₀ (addrNode (Equiv.Perm V) r.1)) ∧
        ∀ r ∈ (nd.σout (z₀ x)).refs,
          TabNodeSorts (routeLiftedU C f conj s C₀) X.letterOf (st x) (TD x).P₀ (addrNode (Equiv.Perm V) r.1))

variable (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)
  (hrc : ∀ a, 0 < (C.datum f conj).readerCount a)

variable (VC : WordClasses (routeLiftedU C f conj s C₀) MV) (reached : (Equiv.Perm V) → Fin MV.blocks → Prop) (ok :
    (Equiv.Perm V) → Fin MV.blocks → Bool)
  (hok : ∀ l c, ok l c = true → reached l c) (hvis : ∀ l c, reached l c → (VC.classOf l c).isSome)
  (hrep : ∀ K', ok (VC.rep K').1 (VC.rep K').2 = true) {nH nG : ℕ} (eH : (Equiv.Perm V) ≃ Fin nH)
  (eG : (C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] (Equiv.Perm V) ≃ Fin nG)
  (L0 B : Context → ℕ) (pre : Context → FoldDefs r)
  (hB : ∀ x, (fibreDefs id (labelsRds W K
      (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
          tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)).length ≤ B x)
  (hL0 : ∀ x, L0 x + (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (TD x).P₀).length *
      tabWidth VC nH nG ≤ B x)
  (hpre : ∀ x j (hj : j < (termDefs VC eH eG (L0 x) (B x) ok (labelsRds W K
      (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
          tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) gs slotVal pairVal
      (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
        (fun x p => termPbAt (routeLiftedU C f conj s C₀) un 𝕍 tabP lensP x (z0P.run x) p)
            (fun x => (kTermProgram arity W K FL).run x) x)).length),
    ∃ h' : B x + j < (pre x).length, (pre x)[B x + j] =
      (termDefs VC eH eG (L0 x) (B x) ok (labelsRds W K
        (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
            tabP
          lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) gs slotVal pairVal
        (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
          (fun x p => termPbAt (routeLiftedU C f conj s C₀) un 𝕍 tabP lensP x (z0P.run x) p) (fun x => (kTermProgram arity W K
              FL).run x) x))[j])
  (hrel0 : ∀ x, ∀ j < (fibreDefs id (labelsRds W K
      (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
          tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)).length,
    FoldRel (𝔇 x) (fun _ _ => False) (labelsLab W K
      (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
          tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) (pre x) j =
      FoldRel (𝔇 x) (fun _ _ => False) (labelsLab W K
        (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
            tabP
          lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)
        (fibreDefs id (labelsRds W K
          (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍
              z0P tabP
            lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)) j)
  (hrelT : ∀ x, ∀ i < (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (TD x).P₀).length, ∀ b l m c Kc,
    FoldRel (𝔇 x) (fun _ _ => False) (labelsLab W K
      (FL.append ((termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍 z0P
          tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) (pre x)
      (tabIdx VC eH eG (L0 x) i b l m c Kc) = fun z =>
      typedTabOk (routeLiftedU C f conj s C₀) X.letterOf (st x) (tw x) (TD x).P₀ (Γ x) reached i b l m c = true ∧
        wordTab VC (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (TD x).P₀)
          (fun z => tdReading ((TD x).D₀ ((𝕔 x) z)) loT un hcount (fun h => (pv x ((𝕔 x) z) h).left) (TD x).P₀ act (TD
              x).κ) (𝔇 x)
          (tabNodeLift (routeLiftedU C f conj s C₀).σ (fun y => un (loT y)) (typedDecoProgram (routeLiftedU C f conj s
              C₀) X.letterOf tl (TD x).P₀)) i b l m.left c Kc z)

set_option quotPrecheck false in
/-- The segment of the terms. -/
local notation "TS" => termSegment (routeLiftedU C f conj s C₀) readers hreaders un hun slotVal arity rangeTP wordP 𝕍
    z0P tabP lensP
    memLabProgram
  (gs.map pairVal) dflt

set_option quotPrecheck false in
/-- The segments after the island cores. -/
local notation "FS" => FL.append ((TS).append RS)


variable (hwordP : ∀ x p, wordP.run (x, p) = (tdWordTokP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d
    (routeLiftedU C f conj s C₀) readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X
    letterP letter_run code code₀ (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) Cw ew).run ((x,
      List.ofFn ((RW x).cz ((𝕔 x) (z₀ x)))), p))

set_option hygiene false in
/-- The representation of the selected words at the cast tuples. -/
local notation "𝔸𝕋" x:max z:max => ((𝒯 x)).A z

set_option hygiene false in
/-- The root of the walk of the text read at the typed terms. -/
local notation "ℝ𝕋" x:max => (ℝ x).recastAL (𝕒 x)



/-- **The inputs of the nodes reached from the root of the walk of the text have the letters of their input words**
(Lemmas 14.36 and 14.37; the hypothesis `hlet` of the term tables): at a tuple `z` of the domain the facts of the walk
at the
four tuples equal to `z` (the operation is a Mal'tsev operation) give the frame invariant at every node reached, passed
to the arms, and the letters of the outputs; the root reads the empty word, the first arm of a composite reads the
input of the composite, the second the output of the first (the move by `1` keeps the selection), and the arms of a
tensor product the two parts of the input (the moves keep the letters). -/
theorem routeTerm_let
    (HoutL : (x : Context) → (a : Fin (arity x) → Fin q) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ →
      Equiv.Perm V → (𝔸𝕋 x a).Sel → (𝔸𝕋 x a).Sel)
    (J : (x : Context) → (Fin 4 → Fin (arity x) → Fin q) → Equiv.Perm V → CExpr (C₀.datum f conj).signature →
      (Fin 4 → List (Fin d)) → ℕ → Prop)
    (hP4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      TermWalkPar4 X.letterOf tl loT hτ un hcount hun arity st tw (fun x => (TD x).P₀) Γ hq hop'
        (fun x a => pv x ((𝕔 x) a)) (fun x a => (TD x).D₀ ((𝕔 x) a)) (fun x => (TD x).κ) code (fun x => (RW x).inProgram)
        (fun x => (RW x).outP) (X := fun _ => X) (fun x => (RW x).ws) (fun x => 𝒯 x) x zs (HoutL x) (J x zs) (ℝ𝕋 x))
    (x : Context)
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => (𝔸𝕋 x z).Sel) d)
    (q' : ℕ)
    (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (fun z => 𝔸𝕋 x z) (HoutL x) carries island (ℝ𝕋 x) v q')
    {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X (RW x).ws v.node = some (E, ps)) (z : Fin (arity x) → Fin q) (hz : (𝔇 x) z) :
    ((𝔸𝕋 x z).den (v.σ z)).map Sigma.fst = E.1 := by
  have h4 := hP4 x (fun _ => z) (fun _ => hz) (fun i => (hop'.malTsev.1 (z i) (z i)).symm)
  have key : J x (fun _ => z) v.ρ v.node (fun _ => v.y z) v.off ∧
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ},
        CExpr.expandVars X (RW x).ws v.node = some (E, ps) → ((𝔸𝕋 x z).den (v.σ z)).map Sigma.fst = E.1 := by
    clear hE
    induction hv with
    | root =>
        refine ⟨h4.hJ₀, fun {E ps} hE => ?_⟩
        change CExpr.expandVars X (RW x).ws (RW x).c = some (E, ps) at hE
        rw [(RW x).hE] at hE
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE)
        rw [RowVisit.recastAL_lit (𝕒 x) (ℝ x) z ((TD x).hσ₀ ((𝕔 x) z)), (𝔸𝕋 x z).den_lit]
        rfl
    | @compL w f₁ g₁ k hw hn _ ih =>
        obtain ⟨hJw, hLw⟩ := ih
        rw [hn] at hJw
        refine ⟨(h4.hJc _ f₁ g₁ _ _ hJw).1, fun {E ps} hE => ?_⟩
        obtain ⟨E₀, ps₀, hE₀⟩ := expands_of_rowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (fun z => 𝔸𝕋 x z)
          (HoutL x) carries island X (ℝ𝕋 x) ⟨_, _, (RW x).hE⟩ w hw.row_visits
        have h₀ := hLw hE₀
        rw [hn] at hE₀
        obtain ⟨u₁, u₂, u₃, e₁, e₂, pf, pg, hf, -, rfl, -⟩ := expandVars_comp_inv hE₀
        have hE' : CExpr.expandVars X (RW x).ws f₁ = some (E, ps) := hE
        rw [hf] at hE'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE').symm
        exact h₀
    | @compR w f₁ g₁ k hw hn _ ih =>
        obtain ⟨hJw, hLw⟩ := ih
        rw [hn] at hJw
        obtain ⟨hJf, hJg⟩ := h4.hJc _ f₁ g₁ _ _ hJw
        refine ⟨hJg, fun {E ps} hE => ?_⟩
        obtain ⟨E₀, ps₀, hE₀⟩ := expands_of_rowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (fun z => 𝔸𝕋 x z)
          (HoutL x) carries island X (ℝ𝕋 x) ⟨_, _, (RW x).hE⟩ w hw.row_visits
        have h₀ := hLw hE₀
        rw [hn] at hE₀
        obtain ⟨u₁, u₂, u₃, e₁, e₂, pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE₀
        have hE' : CExpr.expandVars X (RW x).ws g₁ = some (E, ps) := hE
        rw [hg] at hE'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE').symm
        have hin : ((𝔸𝕋 x z).den ((𝔸𝕋 x z).move 1 (permLift ((RW x).inProgram f₁) w.ρ) (w.σ z))).map Sigma.fst = u₁ := by
          rw [(𝔸𝕋 x z).den_move, LiftedLetters.moveSel_one]
          exact h₀
        exact h4.hletW f₁ hf (fun _ => (w.y z).take (nVars f₁)) w.off w.ρ
          (fun _ => (𝔸𝕋 x z).move 1 (permLift ((RW x).inProgram f₁) w.ρ) (w.σ z)) 0 hJf hin
    | @tensorL w f₁ g₁ k hw hn ih =>
        obtain ⟨hJw, hLw⟩ := ih
        rw [hn] at hJw
        refine ⟨(h4.hJt _ f₁ g₁ _ _ hJw).1, fun {E ps} hE => ?_⟩
        obtain ⟨E₀, ps₀, hE₀⟩ := expands_of_rowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (fun z => 𝔸𝕋 x z)
          (HoutL x) carries island X (ℝ𝕋 x) ⟨_, _, (RW x).hE⟩ w hw.row_visits
        have h₀ := hLw hE₀
        rw [hn] at hE₀
        obtain ⟨u₁, u₂, u₃, u₄, e₁, e₂, pf, pg, hf, -, rfl, -⟩ := expandVars_tensor_inv hE₀
        have hE' : CExpr.expandVars X (RW x).ws f₁ = some (E, ps) := hE
        rw [hf] at hE'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE').symm
        have hk := inLen_spec X (RW x).ws f₁ hf
        show ((𝔸𝕋 x z).den ((𝔸𝕋 x z).move _ _ ((𝔸𝕋 x z).take (inLen (RW x).ws f₁) (w.σ z)))).map Sigma.fst = u₁
        rw [(𝔸𝕋 x z).den_move]
        change TSel.letters _ = u₁
        rw [LiftedLetters.letters_moveSel, (𝔸𝕋 x z).den_take, TSel.letters, List.map_take, h₀, ← hk]
        exact List.take_left
    | @tensorR w f₁ g₁ k hw hn ih =>
        obtain ⟨hJw, hLw⟩ := ih
        rw [hn] at hJw
        refine ⟨(h4.hJt _ f₁ g₁ _ _ hJw).2, fun {E ps} hE => ?_⟩
        obtain ⟨E₀, ps₀, hE₀⟩ := expands_of_rowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (fun z => 𝔸𝕋 x z)
          (HoutL x) carries island X (ℝ𝕋 x) ⟨_, _, (RW x).hE⟩ w hw.row_visits
        have h₀ := hLw hE₀
        rw [hn] at hE₀
        obtain ⟨u₁, u₂, u₃, u₄, e₁, e₂, pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE₀
        have hE' : CExpr.expandVars X (RW x).ws g₁ = some (E, ps) := hE
        rw [hg] at hE'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE').symm
        have hk := inLen_spec X (RW x).ws f₁ hf
        show ((𝔸𝕋 x z).den ((𝔸𝕋 x z).drop (inLen (RW x).ws f₁) (w.σ z))).map Sigma.fst = u₃
        rw [(𝔸𝕋 x z).den_drop, List.map_drop, h₀, ← hk]
        exact List.drop_left
  exact key.2 hE

include hyP htabP hpos hsd hκ hleafU htab hlens hr hz0 hD0 hmemP hlineE hsortE hgs hslot hpair hrc hok hvis hrep hB hL0
  hpre hrel0 hrelT hwordP in
/-- **The table of the input of a leaf reached from the root of the walk of the text** (Lemma 14.36;
`termTab_visit_in_recast` at the typed terms of the walk, `routeTermAlg`): the data of the word node at the token of its
root are read by `termVisP` (`routeTerm_visW`), the tokens of the leaves by `tdWordTokP` (`routeTerm_visTok`), and the
inputs of the nodes reached have the letters of their input words (`routeTerm_let`). -/
theorem routeTermTab_visit_in
    (HoutL : (x : Context) → (a : Fin (arity x) → Fin q) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ →
      Equiv.Perm V → (𝔸𝕋 x a).Sel → (𝔸𝕋 x a).Sel) (hH : ∀ x, HEq (ℍ x) (HoutL x))
    (J : (x : Context) → (Fin 4 → Fin (arity x) → Fin q) → Equiv.Perm V → CExpr (C₀.datum f conj).signature →
      (Fin 4 → List (Fin d)) → ℕ → Prop)
    (hP4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      TermWalkPar4 X.letterOf tl loT hτ un hcount hun arity st tw (fun x => (TD x).P₀) Γ hq hop'
        (fun x a => pv x ((𝕔 x) a)) (fun x a => (TD x).D₀ ((𝕔 x) a)) (fun x => (TD x).κ) code (fun x => (RW x).inProgram)
        (fun x => (RW x).outP) (X := fun _ => X) (fun x => (RW x).ws) (fun x => 𝒯 x) x zs (HoutL x) (J x zs) (ℝ𝕋 x))
    {x : Context} {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q)
      (fun z => ((𝔸 x) z).Sel) d} {q' : ℕ}
    (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v q')
    (hleaf : IsLeafC v.node) {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X (RW x).ws v.node = some (E, ps))
    (hp : EvenProg.rootAt q' v.node < (rangeTP.run x).length) (hw : wordP.run (x, EvenProg.rootAt q' v.node) = true)
    (hdl : ∀ y, (∀ l, MV.isLine ((routeLiftedU C f conj s C₀).lo l (X.letterOf y))) →
      ∀ l, MV.isLine ((routeLiftedU C f conj s C₀).lo l (X.letterOf (dualLetter y))))
    (c : Fin MV.blocks) (Kc : Fin VC.classes) (z : Fin (arity x) → Fin q) :
    FoldRel (𝔇 x) (fun _ _ => False) (labelsLab W K (FS) x) (pre x)
        (termIdx VC (B x) ((termInProgram rangeTP wordP (termPbProgram (routeLiftedU C f conj s C₀) un 𝕍 z0P tabP lensP)).run
          (x, EvenProg.rootAt q' v.node)) c Kc) z ↔
      ok v.ρ c = true ∧ (𝔇 x) z ∧
        (MV.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((𝔸 x) z).den (v.σ z))
          (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ)) c).bind
          (VC.classOf (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ)) = some Kc :=
  termTab_visit_in_recast (lo := X.letterOf) (tl := tl) (loT := loT) (hτ := hτ) (untyped := un) (hcount := hcount)
    (hun := hun) (arity := arity) (st := st) (tw := tw) (P := fun x => (TD x).P₀) (Γ := Γ) (hq := hq) (hop := hop')
    (pv := fun x a => pv x ((𝕔 x) a)) (D₀ := fun x a => (TD x).D₀ ((𝕔 x) a)) (κ := fun x => (TD x).κ)
    (𝔻 := fun x => 𝔇 x) (visP := 𝕍) (tabP := tabP) (hlo := hlo) (hdual := hdual) (hmate := hmate) (hunlo := hunlo)
    (hpos := hpos) (hsd := hsd) (hκ := hκ) (hinj := hinj) (code := code) (inProgram := fun x => (RW x).inProgram)
    (outP := fun x => (RW x).outP) (X := fun _ => X) (ws := fun x => (RW x).ws) (hinP := fun x => (RW x).hinP)
    (houtP := fun x => (RW x).houtP) (hleafU := hleafU) (carries := fun _ => carries) (island := fun _ => island)
    (𝒜 := fun x => 𝒯 x) (lensP := lensP) (rangeTP := rangeTP) (wordP := wordP) (z0P := z0P) (slotVal := slotVal)
    (memLabProgram := memLabProgram) (dflt := dflt) (htab := htab) (hlens := hlens) (hr := hr) (z₀ := z₀) (hz0 := hz0)
    (hD0 := hD0) (pairVal := pairVal) (gs := gs) (W := W) (K := K) (FL := FL) (RS := RS) (hmemP := hmemP)
    (hlineE := hlineE) (hsortE := hsortE) (hgs := hgs) (hslot := hslot) (hpair := hpair) (hrc := hrc) (VC := VC)
    (reached := reached)
    (ok := ok) (hok := hok) (hvis := hvis) (hrep := hrep) (eH := eH) (eG := eG) (L0 := L0) (B := B) (pre := pre)
    (hB := hB) (hL0 := hL0) (hpre := hpre) (hrel0 := hrel0) (hrelT := hrelT) (HoutL := HoutL) (J := J)
    (v₀ := fun x => ℝ𝕋 x) (hlet := fun x' v' q'' hv' _ _ hE' z' hz' => routeTerm_let C f conj s laws C₀ A act readers
        hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL carries island arity
      RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run code₀ Cw ew hunlo hS
          tl
      loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD htl hloT hvals HoutL J hP4 x' v' q'' hv' hE' z' hz') (hP4 :=
          hP4)
    (hvisW := fun x' v' q'' hv' hleaf' z' hz' => routeTerm_visW C f conj s laws C₀ A act readers hreaders hq code hrd
        hrL M
      τ X Asel Φ words op hop couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP
      islandTokProgram bits envInP letterP letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate
      hinj TD htl hloT hvals yP hyP tabP htabP HoutL hH x' v' q'' hv' hleaf' z' hz')
    (hvisTok := fun x' p' _ hw' => routeTerm_visTok C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel
      Φ words op hop couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits
      envInP letterP letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD htl hloT
      hvals wordP z₀ hD0 hwordP HoutL hH x' p' hw')
    (AL' := fun x => 𝔸 x) (hA := fun x => 𝕒 x) (HoutL' := fun x => ℍ x) (hH := hH) (v₀' := fun x => ℝ x)
    (hv₀ := fun _ => rfl) (hv := hv) (hleaf := hleaf) (hE := hE) (hp := hp) (hw := hw) (hdl := hdl)
    (c := c) (Kc := Kc) (z := z)

include hyP htabP hpos hsd hκ hleafU htab hlens hr hz0 hD0 hmemP hlineE hsortE hgs hslot hpair hrc hok hvis hrep hB hL0
  hpre hrel0 hrelT hwordP in
/-- **The table of the output of a leaf reached from the root of the walk of the text** (Lemma 14.36;
`termTab_visit_out_recast` at the typed terms of the walk, `routeTermAlg`, with `routeTerm_visW`, `routeTerm_visTok`
and `routeTerm_let`). -/
theorem routeTermTab_visit_out
    (HoutL : (x : Context) → (a : Fin (arity x) → Fin q) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ →
      Equiv.Perm V → (𝔸𝕋 x a).Sel → (𝔸𝕋 x a).Sel) (hH : ∀ x, HEq (ℍ x) (HoutL x))
    (J : (x : Context) → (Fin 4 → Fin (arity x) → Fin q) → Equiv.Perm V → CExpr (C₀.datum f conj).signature →
      (Fin 4 → List (Fin d)) → ℕ → Prop)
    (hP4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, (𝔇 x) (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      TermWalkPar4 X.letterOf tl loT hτ un hcount hun arity st tw (fun x => (TD x).P₀) Γ hq hop'
        (fun x a => pv x ((𝕔 x) a)) (fun x a => (TD x).D₀ ((𝕔 x) a)) (fun x => (TD x).κ) code (fun x => (RW x).inProgram)
        (fun x => (RW x).outP) (X := fun _ => X) (fun x => (RW x).ws) (fun x => 𝒯 x) x zs (HoutL x) (J x zs) (ℝ𝕋 x))
    {x : Context} {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q)
      (fun z => ((𝔸 x) z).Sel) d} {q' : ℕ}
    (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v q')
    (hleaf : IsLeafC v.node) {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X (RW x).ws v.node = some (E, ps))
    (hp : EvenProg.rootAt q' v.node < (rangeTP.run x).length) (hw : wordP.run (x, EvenProg.rootAt q' v.node) = true)
    (hdl : ∀ y, (∀ l, MV.isLine ((routeLiftedU C f conj s C₀).lo l (X.letterOf y))) →
      ∀ l, MV.isLine ((routeLiftedU C f conj s C₀).lo l (X.letterOf (dualLetter y))))
    (c : Fin MV.blocks) (Kc : Fin VC.classes) (z : Fin (arity x) → Fin q) :
    FoldRel (𝔇 x) (fun _ _ => False) (labelsLab W K (FS) x) (pre x)
        (termIdx VC (B x) ((termOutProgram rangeTP wordP (termPbProgram (routeLiftedU C f conj s C₀) un 𝕍 z0P tabP lensP)).run
          (x, EvenProg.rootAt q' v.node)) c Kc) z ↔
      ok v.ρ c = true ∧ (𝔇 x) z ∧
        (MV.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((𝔸 x) z).den ((ℍ x) z v.node (v.y z) v.off
            v.ρ (v.σ z)))
          (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ)) c).bind
          (VC.classOf (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ)) = some Kc :=
  termTab_visit_out_recast (lo := X.letterOf) (tl := tl) (loT := loT) (hτ := hτ) (untyped := un) (hcount := hcount)
    (hun := hun) (arity := arity) (st := st) (tw := tw) (P := fun x => (TD x).P₀) (Γ := Γ) (hq := hq) (hop := hop')
    (pv := fun x a => pv x ((𝕔 x) a)) (D₀ := fun x a => (TD x).D₀ ((𝕔 x) a)) (κ := fun x => (TD x).κ)
    (𝔻 := fun x => 𝔇 x) (visP := 𝕍) (tabP := tabP) (hlo := hlo) (hdual := hdual) (hmate := hmate) (hunlo := hunlo)
    (hpos := hpos) (hsd := hsd) (hκ := hκ) (hinj := hinj) (code := code) (inProgram := fun x => (RW x).inProgram)
    (outP := fun x => (RW x).outP) (X := fun _ => X) (ws := fun x => (RW x).ws) (hinP := fun x => (RW x).hinP)
    (houtP := fun x => (RW x).houtP) (hleafU := hleafU) (carries := fun _ => carries) (island := fun _ => island)
    (𝒜 := fun x => 𝒯 x) (lensP := lensP) (rangeTP := rangeTP) (wordP := wordP) (z0P := z0P) (slotVal := slotVal)
    (memLabProgram := memLabProgram) (dflt := dflt) (htab := htab) (hlens := hlens) (hr := hr) (z₀ := z₀) (hz0 := hz0)
    (hD0 := hD0) (pairVal := pairVal) (gs := gs) (W := W) (K := K) (FL := FL) (RS := RS) (hmemP := hmemP)
    (hlineE := hlineE) (hsortE := hsortE) (hgs := hgs) (hslot := hslot) (hpair := hpair) (hrc := hrc) (VC := VC)
    (reached := reached)
    (ok := ok) (hok := hok) (hvis := hvis) (hrep := hrep) (eH := eH) (eG := eG) (L0 := L0) (B := B) (pre := pre)
    (hB := hB) (hL0 := hL0) (hpre := hpre) (hrel0 := hrel0) (hrelT := hrelT) (HoutL := HoutL) (J := J)
    (v₀ := fun x => ℝ𝕋 x) (hlet := fun x' v' q'' hv' _ _ hE' z' hz' => routeTerm_let C f conj s laws C₀ A act readers
        hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL carries island arity
      RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run code₀ Cw ew hunlo hS
          tl
      loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD htl hloT hvals HoutL J hP4 x' v' q'' hv' hE' z' hz') (hP4 :=
          hP4)
    (hvisW := fun x' v' q'' hv' hleaf' z' hz' => routeTerm_visW C f conj s laws C₀ A act readers hreaders hq code hrd
        hrL M
      τ X Asel Φ words op hop couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP
      islandTokProgram bits envInP letterP letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate
      hinj TD htl hloT hvals yP hyP tabP htabP HoutL hH x' v' q'' hv' hleaf' z' hz')
    (hvisTok := fun x' p' _ hw' => routeTerm_visTok C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel
      Φ words op hop couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits
      envInP letterP letter_run code₀ Cw ew hunlo hS tl loT hcount hτ st tw Γ hop' pv hlo hdual hmate hinj TD htl hloT
      hvals wordP z₀ hD0 hwordP HoutL hH x' p' hw')
    (AL' := fun x => 𝔸 x) (hA := fun x => 𝕒 x) (HoutL' := fun x => ℍ x) (hH := hH) (v₀' := fun x => ℝ x)
    (hv₀ := fun _ => rfl) (hv := hv) (hleaf := hleaf) (hE := hE) (hp := hp) (hw := hw) (hdl := hdl)
    (c := c) (Kc := Kc) (z := z)

end Route

end SymPlGH.Record.Direct
