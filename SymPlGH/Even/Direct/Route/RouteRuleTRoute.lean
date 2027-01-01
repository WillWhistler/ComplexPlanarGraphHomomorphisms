module

public import SymPlGH.Even.Direct.Route.RouteRuleT
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTables
public import SymPlGH.Even.Direct.Route.RouteTransportRows
public import SymPlGH.Even.Direct.Route.RouteBentRows
public import SymPlGH.Even.Direct.WordProgramNodes
public import SymPlGH.Even.Direct.Route.RouteTransportLines

/-!
# The rule of the transports of the walk of the route

See Lemma 14.36 (at a fixed local node over the bent strip, with the direction fibres of the
child) and Lemma 14.37, read at the lifts of the route (Lemma 13.25).

The direction of the bent strip of a transport node of the walk at a column (`routeTransportDirv`): the direction
(`ProbeTables.stripDir` at the columns reached at the lift) of the probe rows of the bent strip of the typed travelling
word of its source port word (`transportStripRow`) at the consistent labelling of the bent strip (`routeStripLab`).
At every transport node visited by the walk of a text of the route, its expansion is a table entry, untwisted, whose
typed image is a line expression, it has no variable, its input has the letters of its source port word, and it reads
the outputs of the consistent labellings (`RouteWalkAt.table`); so its support at a column is the set of the tuples of
the domain at which the column is reached, the input has the old current at a slot, the direction is a representative
and the read table passes at the typed old current and the representative (`routeTransport_rows`, by
`routeTransport_suppAt_iff`). In the form of the table leaves this is the rule of the transports (`routeRuleT`, by
`routeRuleT_of_rows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

section Spell

/-- **The word program spelling a word**: the empty word, or the program of the tail followed by the letter and the
concatenation of the letter with the tail. -/
def spellProgram : Word → WordProgram
  | [] => [.empty]
  | a :: w => spellProgram w ++ [.letter a.1 a.2, .cat (spellProgram w).length ((spellProgram w).length - 1)]

/-- The spelling program of a word is nonempty. -/
theorem length_spellProgram_pos : ∀ w : Word, 0 < (spellProgram w).length
  | [] => by simp [spellProgram]
  | a :: w => by simp [spellProgram]

/-- The last node of the program spelling a word expands to the word. -/
theorem spellProgram_word : ∀ w : Word, (spellProgram w).word ((spellProgram w).length - 1) = w
  | [] => rfl
  | a :: w => by
      have hpos := length_spellProgram_pos w
      have hsp : spellProgram (a :: w) = (spellProgram w ++ [WordNode.letter a.1 a.2]) ++
          [WordNode.cat (spellProgram w).length ((spellProgram w).length - 1)] := by
        simp [spellProgram]
      have hlen : (spellProgram (a :: w)).length - 1 = (spellProgram w ++ [WordNode.letter a.1 a.2]).length := by
        simp [spellProgram]
      rw [hlen, hsp, WordProgram.word_snoc']
      simp only [WordNode.read]
      rw [WordProgram.word_snoc', WordProgram.word_append _ _ (by omega), spellProgram_word w]
      rfl

/-- The decorated node of a word node, with no decoration. -/
def DecoNode.ofWordNode : WordNode ℕ ℕ → DecoNode
  | .empty => .empty
  | .letter a b => .letter ((a, b), (0, 0))
  | .cat x y => .cat x y
  | .dual x => .dual x

/-- Erasing the decorations of the undecorated nodes of a word program gives the program back. -/
theorem eraseDecorated_map_ofWordNode (ws : WordProgram) : eraseDecorated (ws.map DecoNode.ofWordNode) = ws := by
  unfold eraseDecorated
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_mapIdx, List.getElem_map]
    generalize ws[i] = n
    cases n <;> rfl

/-- **Every word is a port word of a decorated program.** -/
theorem exists_pw_eq (w : Word) : ∃ (P : DecoProgram) (i : ℕ) (fb : Bool), pw (eraseDecorated P) i (!fb) = w :=
  ⟨(spellProgram w).map DecoNode.ofWordNode, (spellProgram w).length - 1, true, by
    simp only [pw, portWordAt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      eraseDecorated_map_ofWordNode]
    exact spellProgram_word w⟩

end Spell

section Route

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (hcanon : ∀ m, cur m → canonName κ.names m = m)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)
  {trLabel : ℕ} {rail : Letter → Bool}
  {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
  (htable : TransportTableRead (C₀.routeExpansion f conj rail table₀) (fun N => C₀.lo (N, false)) (routeTr κ)
    (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) trLabel)
  (hcurT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
    table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → cur N)
  {Q : Letter → Prop}
  (hQT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
    table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → ∀ y ∈ Y, Q y)
  (ws : WordProgram) {laws : (TD.datum f conj).Laws} {Mo : MoritaLines (TD.datum f conj) laws}
  {hsize : ∀ b, 0 < Mo.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {P' : DecoProgram}
  {ET : EvenTables Mo hsize Λ val}
  {couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj)} {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
  (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d)

/-- **The typed travelling word of a port word read from the lift of a node**: every letter of the port word typed at
its own left lift from the left lift of the word at `ρ`. -/
def routeTW (ws' : WordProgram) (p : ℕ × Bool) (ρ : Equiv.Perm V) : Word :=
  typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) (portWordAt ws' p)
    (leftLift (routeLifted TD f conj s).σ ((portWordAt ws' p).map C₀.lo) ρ)

/-- **The direction of the bent strip of a transport node at a column and a tuple** (Lemmas 14.36 and 14.37): at a
table node with source port word `p` and target port word `q`, when the bent strip of the typed travelling word of `p`
is forced, the direction at the columns reached at the lift (`ProbeTables.stripDir`) of the probe rows of the bent
strip (`transportStripRow`) at its consistent labelling (`routeStripLab`), at the selected input and output words at
the left lifts of the port words; the last value otherwise. -/
def routeTransportDirv (ML : MultLines Mo hsize) (Pt : ProbeTables Mo hsize Λ val)
    (readers : Fin (C₀.datum f conj).letters → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    (ws' : WordProgram) {Nz qz : ℕ}
    (AL : (Fin Nz → Fin qz) → LiftSelAlg (C₀.datum f conj).letters readers (TD.datum f conj).Perms (Equiv.Perm V)
      ((routeLifted TD f conj s).moveSel readers hreaders))
    (HoutL : (z : Fin Nz → Fin qz) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V →
      (AL z).Sel → (AL z).Sel)
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin Nz → Fin qz) (fun z => (AL z).Sel) d)
    (col : Fin Mo.blocks) (z : Fin Nz → Fin qz) : Fin (Pt.n + 1) :=
  match v.node with
  | .table _ p q =>
    if hF : Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate
        (routeTW (C₀ := C₀) TD s f conj ws' p v.ρ).dropLast (lastCur (routeTW (C₀ := C₀) TD s f conj ws' p v.ρ))) then
      Pt.stripDir (fun c => (routeLifted TD f conj s).Reached Mo v.ρ c)
        (transportStripRow (lo := stateLoT TD s) (cl := stateCl TD s cur m₀) (tr := stateTrT κ s cur m₀)
          (tp := stateTpT TD H s hTC f conj cur m₀) (tin := stateTpT_input TD H s hTC f conj hcs hm₀)
          (tout := stateTpT_output TD H s hTC f conj hcs hct hm₀) (cupG := stateCupG TD s f conj mate) ML TD.lo
          (routeTW (C₀ := C₀) TD s f conj ws' p v.ρ).dropLast (lastCur (routeTW (C₀ := C₀) TD s f conj ws' p v.ρ))
          (routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _ hF)
          (fun z => (routeLifted TD f conj s).selWord readers hreaders ((AL z).den (v.σ z))
            (leftLift (routeLifted TD f conj s).σ ((portWordAt ws' p).map C₀.lo) v.ρ))
          (fun z => (routeLifted TD f conj s).selWord readers hreaders
            ((AL z).den (HoutL z v.node (v.y z) v.off v.ρ (v.σ z)))
            (leftLift (routeLifted TD f conj s).σ ((portWordAt ws' q).map C₀.lo) v.ρ))) col z
    else Fin.last _
  | _ => Fin.last _

/-- At a transport node whose bent strip is forced, the direction is that of the probe rows of the bent strip at its
consistent labelling. -/
theorem routeTransportDirv_table (ML : MultLines Mo hsize) (Pt : ProbeTables Mo hsize Λ val)
    (readers : Fin (C₀.datum f conj).letters → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    (ws' : WordProgram) {Nz qz : ℕ}
    (AL : (Fin Nz → Fin qz) → LiftSelAlg (C₀.datum f conj).letters readers (TD.datum f conj).Perms (Equiv.Perm V)
      ((routeLifted TD f conj s).moveSel readers hreaders))
    (HoutL : (z : Fin Nz → Fin qz) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V →
      (AL z).Sel → (AL z).Sel)
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin Nz → Fin qz) (fun z => (AL z).Sel) d)
    {l : ℕ} {p q : ℕ × Bool} (hn : v.node = .table l p q)
    (hF : Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate
        (routeTW (C₀ := C₀) TD s f conj ws' p v.ρ).dropLast (lastCur (routeTW (C₀ := C₀) TD s f conj ws' p v.ρ))))
    (col : Fin Mo.blocks) (z : Fin Nz → Fin qz) :
    routeTransportDirv TD H s hTC f conj hcs hct hm₀ mate ML Pt readers hreaders ws' AL HoutL v col z =
      Pt.stripDir (fun c => (routeLifted TD f conj s).Reached Mo v.ρ c)
        (transportStripRow (lo := stateLoT TD s) (cl := stateCl TD s cur m₀) (tr := stateTrT κ s cur m₀)
          (tp := stateTpT TD H s hTC f conj cur m₀) (tin := stateTpT_input TD H s hTC f conj hcs hm₀)
          (tout := stateTpT_output TD H s hTC f conj hcs hct hm₀) (cupG := stateCupG TD s f conj mate) ML TD.lo
          (routeTW (C₀ := C₀) TD s f conj ws' p v.ρ).dropLast (lastCur (routeTW (C₀ := C₀) TD s f conj ws' p v.ρ))
          (routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _ hF)
          (fun z => (routeLifted TD f conj s).selWord readers hreaders ((AL z).den (v.σ z))
            (leftLift (routeLifted TD f conj s).σ ((portWordAt ws' p).map C₀.lo) v.ρ))
          (fun z => (routeLifted TD f conj s).selWord readers hreaders
            ((AL z).den (HoutL z v.node (v.y z) v.off v.ρ (v.σ z)))
            (leftLift (routeLifted TD f conj s).σ ((portWordAt ws' q).map C₀.lo) v.ρ))) col z := by
  unfold routeTransportDirv
  split
  · next l' p'' q'' heq =>
      rw [hn] at heq
      injection heq with h₁ h₂ h₃
      subst h₂ h₃
      rw [dite_eq_left hF]
  · next hne =>
      exact absurd hn (hne l p q)


include hcs hct hm₀ hcanon mate hI htable hcurT hQT in
/-- **The rows of the transports of the walk of a text of the route** (Lemma 14.36, at a fixed local node over the
bent strip; Lemmas 13.25 and 14.37): at a transport node visited by the walk whose source port word is `Y₀`
followed by the current `N₀`, the support at a column is the set of the tuples of the domain at which the column is
reached at the lift, the input has the old current at a slot `sN`, the direction of the bent strip
(`routeTransportDirv`) is a representative `r`, and the read table passes at the typed old current at `sN` and `r`
(`routeTransport_suppAt_iff` with the facts of the walk at the node, `RouteWalkAt.table`, the typed image of the
entry a line expression, and the consistent labelling of the forced bent strip, `routeStripLab`). -/
theorem routeTransport_rows
    {hF' : ∀ a, Forced (TD.datum f conj) laws
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a)}
    (W : WordLines Mo) (ML : MultLines Mo hsize)
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (hFcup : ∀ a, Forced (TD.datum f conj) laws
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (cups : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (cupRep 1))
    (caps : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (capRep 1))
    (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x M))
    (hletterT : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT laws TD.lo
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) hF' [a] p = 0)
    (hcupL : ∀ a : Letter, Mo.isLine (TD.lo a) →
      LineExpr Mo (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (dualLetter a)))
    (hcount : ∀ a : Letter, Mo.isLine (TD.lo a) →
      (TD.datum f conj).readerCount (TD.lo (dualLetter a)) = (TD.datum f conj).readerCount (TD.lo a))
    (hf : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a)
    (hrow : ∀ x, Mo.isLine x → ∀ (j : Fin ((TD.datum f conj).readerCount x)) (c : Fin Mo.blocks),
      ∃ c', 0 < Mo.mult x j c c')
    {Pt : ProbeTables Mo hsize Λ val} {Rd : ReadTables Pt ET}
    {gateE : Letter → ℕ → (TD.datum f conj).Perms → Pt.LEntry}
    {idE : (Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) → (TD.datum f conj).Perms →
      Fin Mo.blocks → Pt.Entry}
    (hgateE : ∀ (y : Letter), (∃ x, Q x ∧ untypeL y = canonLetter κ.names x) → ∀ (M' : ℕ)
      (h : (TD.datum f conj).Perms)
      (ℓg : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M')),
      (TD.datum f conj).ConsistentNode laws
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M') ℓg →
      Pt.LRepresents (gateE y M' h)
        ([stateLoT TD s (stateTrT κ s cur m₀ y M') (dualLetter y)] ++
          ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M')] ++ [stateLoT TD s M' y]))
        (ML.lmat (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
          (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
          (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj mate) y M') ℓg h))
    (hidE : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
      (t : (TD.datum f conj).Perms) (c : Fin Mo.blocks),
      Pt.Represents (idE x t c) (ML.prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hreadT : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (c' : Fin Mo.blocks)
      (r : Fin Pt.n), InLines ET.rep (Mo.readRow hsize [x] rfl c' (Pt.rep r)))
    (hSB : ∀ (Y : Word) (N : ℕ), PortNest.StripBank (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
      (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
      (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj mate)) ML Pt Y.reverse N
      (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]) 1)
    (hred : SymPlGH.Evaluation.Odd.Record.ReducedFamily L.K Pt.rep)
    {readers : Fin (C₀.datum f conj).letters → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {un : Fin (TD.datum f conj).letters → Fin (C₀.datum f conj).letters}
    {hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x)}
    (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a)
    {A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    (hA : TwistLaws (TD.datum f conj) A act) (hact : ∀ g, act 1 g = g) (hrL : ∀ a, readers a ≤ d)
    (Asel : SelAlg (TD.datum f conj)) {q : ℕ} (hq : (TD.datum f conj).slotWidth ≤ q)
    {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((TD.datum f conj).slots t))} {Φ : Finset (TD.datum f conj).sorts}
    {words : List GroupWordNode} {op : Fin q → Fin q → Fin q → Fin q}
    {hop : TwistOperation ((TD.datum f conj).sortFrame hq Φ) op}
    {carries : Fin (C₀.datum f conj).signature.coupons → Bool} {island : CExpr (C₀.datum f conj).signature → Bool}
    {Context : Type}
    (RW : Context → RouteWalkAt TD f conj s laws C₀ A act readers hreaders hq code hr hrL Mo τ
      (C₀.routeExpansion f conj rail table₀) Asel Φ words op hop
      (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) carries island)
    (hposR : ∀ a, 0 < readers a) (hτ : SlotTwist (routeLiftedU TD f conj s C₀) A act readers hreaders τ)
    (hΦall : ∀ x, (TD.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
    (couponLettersL : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
      (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut ρ k g tu).letters =
        (C₀.datum f conj).signature.output k)
    (hact1 : ∀ t, act t 1 = 1)
    (hcurL : ∀ N, cur N → ∀ l, Mo.isLine ((routeLifted TD f conj s).lo l (C₀.lo (N, false))))
    (hYL : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
      table₀ trLabel u v = some e → ∀ y ∈ u, ∀ l, Mo.isLine ((routeLifted TD f conj s).lo l (C₀.lo y))) :
    ∀ x (v₁ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples TD f conj s laws C₀ hq (C₀.routeExpansion f conj rail table₀) (RW x).ws (RW x).hE)
        (fun z => ((RW x).AL z).Sel) d) t,
      RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries island (RW x).root v₁ t →
      ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ (Y₀ : Word) (N₀ : ℕ),
        portWordAt (RW x).ws p = Y₀ ++ [(N₀, false)] → ∀ col z,
          v₁.suppAt W (routeLiftedU TD f conj s C₀) readers hreaders (routeMat C₀ f conj) A act
            (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) hsize code hr hrL
            (C₀.routeExpansion f conj rail table₀) (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
            (RW x).D z ∧ (routeLiftedU TD f conj s C₀).Reached Mo v₁.ρ col ∧
              ∃ (sN : Fin (readers (C₀.lo (N₀, false)))) (r' : Fin Pt.n),
                (((RW x).AL z).den (v₁.σ z))[Y₀.length]? = some ⟨C₀.lo (N₀, false), sN⟩ ∧
                routeTransportDirv TD H s hTC f conj hcs hct hm₀ mate ML Pt readers hreaders (RW x).ws (RW x).AL
                  (RW x).HoutL v₁ col z = r'.castSucc ∧
                ∃ μ, Rd.rd ⟨(routeLiftedU TD f conj s C₀).lo
                    (wordPerm (routeLiftedU TD f conj s C₀).σ (Y₀.map C₀.lo) *
                      leftLift (routeLiftedU TD f conj s C₀).σ ((portWordAt (RW x).ws p).map C₀.lo) v₁.ρ)
                    (C₀.lo (N₀, false)), finCongr (hreaders _ _).symm sN⟩ col r' = some (some μ) := by
  intro x v₁ t hv p p' hn Y₀ N₀ hp col z
  obtain ⟨e, he, hU, hy, hlet, hlab, hout⟩ :=
    (RW x).table hposR hpos hτ hΦall hτΦ couponLettersL hact1 v₁ hv hn
  obtain ⟨P₁, i, fb, hpw₁⟩ := exists_pw_eq (routeTW (C₀ := C₀) TD s f conj (RW x).ws p v₁.ρ)
  have key := routeTransport_suppAt_iff TD H s hTC f conj hcs hct hm₀ hcanon mate I hI htable hcurT hQT (RW x).ws
    code hr (hF' := hF') W ML couponLetters hFcup cups caps natural hletterT hcupL hcount hf hc hpos hrow
    (Pt := Pt) (Rd := Rd) (gateE := gateE) (idE := idE) hgateE hidE hreadT hSB hred hunlo hA hact hrL (RW x).wp Asel
    (RW x).O (RW x).AL (RW x).HoutL (RW x).D p p' e he hU Y₀ N₀ hp v₁ hn i fb hpw₁
    (lineExpr_typedImage_transportTable I htable (fun _ => rfl) cur hcurL hct hcurT hYL _ _ e he v₁.ρ hU) hy hlet
    hlab hout
  obtain ⟨Yt, Nt, hpwt, hYQ, -⟩ := transportNodeT_route TD H s hTC f conj hcs hct hm₀ hcanon I hI mate htable hcurT
    hQT (RW x).ws P₁ p p' e he v₁.ρ hU i fb hpw₁
  have hF : Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate
      (routeTW (C₀ := C₀) TD s f conj (RW x).ws p v₁.ρ).dropLast
        (lastCur (routeTW (C₀ := C₀) TD s f conj (RW x).ws p v₁.ρ))) := by
    rw [← hpw₁, hpwt, List.dropLast_concat, lastCur_snoc]
    exact forced_routeStripNest TD H s hTC f conj hcs hct hm₀ mate
      (fun N y => forced_cupAtCur (stateLoT_eq TD s) (stateLoT_far TD s (cur := cur) (m₀ := m₀) mate) hFcup N y)
      (natural_stateTpT TD H s hTC f conj natural) Yt Nt hYQ
  rw [hpw₁] at key
  rw [routeTransportDirv_table TD H s hTC f conj hcs hct hm₀ mate ML Pt readers hreaders (RW x).ws (RW x).AL
    (RW x).HoutL v₁ hn hF col z]
  exact key (routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _ hF)
    (consistent_routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _ hF) col z

include hcs hct hm₀ hcanon mate hI htable hcurT hQT in
/-- **The rule of the transports of the walk of the route in the form of the table leaves** (Lemma 14.36; the
hypothesis `hRuleT` of `routeLeaves_final`): at a transport node visited by the walk, the support at a column is the
set of the tuples of the domain at which the column is reached at the lift, the last leg of the input is the code of a
slot `a` of the letter of the last current (`tableEndLetter`), the direction of the bent strip (`routeTransportDirv`)
is a representative `b`, and the read table at the slot of the last letter passes at `b` (`OkvLast`)
(`routeRuleT_of_rows` at `routeTransport_rows`; the source port words of the transports end with a current by
`htable`, and the inputs have their letters by `RouteWalkAt.table`). -/
theorem routeRuleT
    {hF' : ∀ a, Forced (TD.datum f conj) laws
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a)}
    (W : WordLines Mo) (ML : MultLines Mo hsize)
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (hFcup : ∀ a, Forced (TD.datum f conj) laws
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (cups : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (cupRep 1))
    (caps : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (capRep 1))
    (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x M))
    (hletterT : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT laws TD.lo
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) hF' [a] p = 0)
    (hcupL : ∀ a : Letter, Mo.isLine (TD.lo a) →
      LineExpr Mo (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (dualLetter a)))
    (hcount : ∀ a : Letter, Mo.isLine (TD.lo a) →
      (TD.datum f conj).readerCount (TD.lo (dualLetter a)) = (TD.datum f conj).readerCount (TD.lo a))
    (hf : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a)
    (hrow : ∀ x, Mo.isLine x → ∀ (j : Fin ((TD.datum f conj).readerCount x)) (c : Fin Mo.blocks),
      ∃ c', 0 < Mo.mult x j c c')
    {Pt : ProbeTables Mo hsize Λ val} {Rd : ReadTables Pt ET}
    {gateE : Letter → ℕ → (TD.datum f conj).Perms → Pt.LEntry}
    {idE : (Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) → (TD.datum f conj).Perms →
      Fin Mo.blocks → Pt.Entry}
    (hgateE : ∀ (y : Letter), (∃ x, Q x ∧ untypeL y = canonLetter κ.names x) → ∀ (M' : ℕ)
      (h : (TD.datum f conj).Perms)
      (ℓg : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M')),
      (TD.datum f conj).ConsistentNode laws
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M') ℓg →
      Pt.LRepresents (gateE y M' h)
        ([stateLoT TD s (stateTrT κ s cur m₀ y M') (dualLetter y)] ++
          ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M')] ++ [stateLoT TD s M' y]))
        (ML.lmat (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
          (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
          (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj mate) y M') ℓg h))
    (hidE : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
      (t : (TD.datum f conj).Perms) (c : Fin Mo.blocks),
      Pt.Represents (idE x t c) (ML.prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hreadT : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (c' : Fin Mo.blocks)
      (r : Fin Pt.n), InLines ET.rep (Mo.readRow hsize [x] rfl c' (Pt.rep r)))
    (hSB : ∀ (Y : Word) (N : ℕ), PortNest.StripBank (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
      (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
      (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj mate)) ML Pt Y.reverse N
      (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]) 1)
    (hred : SymPlGH.Evaluation.Odd.Record.ReducedFamily L.K Pt.rep)
    {readers : Fin (C₀.datum f conj).letters → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {un : Fin (TD.datum f conj).letters → Fin (C₀.datum f conj).letters}
    {hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x)}
    (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a)
    {A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    (hA : TwistLaws (TD.datum f conj) A act) (hact : ∀ g, act 1 g = g) (hrL : ∀ a, readers a ≤ d)
    (Asel : SelAlg (TD.datum f conj)) {q : ℕ} (hq : (TD.datum f conj).slotWidth ≤ q)
    {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((TD.datum f conj).slots t))} {Φ : Finset (TD.datum f conj).sorts}
    {words : List GroupWordNode} {op : Fin q → Fin q → Fin q → Fin q}
    {hop : TwistOperation ((TD.datum f conj).sortFrame hq Φ) op}
    {carries : Fin (C₀.datum f conj).signature.coupons → Bool} {island : CExpr (C₀.datum f conj).signature → Bool}
    {Context : Type}
    (RW : Context → RouteWalkAt TD f conj s laws C₀ A act readers hreaders hq code hr hrL Mo τ
      (C₀.routeExpansion f conj rail table₀) Asel Φ words op hop
      (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) carries island)
    (hposR : ∀ a, 0 < readers a) (hτ : SlotTwist (routeLiftedU TD f conj s C₀) A act readers hreaders τ)
    (hΦall : ∀ x, (TD.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
    (couponLettersL : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
      (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut ρ k g tu).letters =
        (C₀.datum f conj).signature.output k)
    (hact1 : ∀ t, act t 1 = 1)
    (hcurL : ∀ N, cur N → ∀ l, Mo.isLine ((routeLifted TD f conj s).lo l (C₀.lo (N, false))))
    (hYL : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
      table₀ trLabel u v = some e → ∀ y ∈ u, ∀ l, Mo.isLine ((routeLifted TD f conj s).lo l (C₀.lo y)))
    {r : ℕ} (hs : Fintype.card (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)) ≤ r) (dl : Fin r) :
    ∀ x (v₁ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples TD f conj s laws C₀ hq (C₀.routeExpansion f conj rail table₀) (RW x).ws (RW x).hE)
        (fun z => ((RW x).AL z).Sel) d) t,
      RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries island (RW x).root v₁ t →
      ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ col z,
        v₁.suppAt W (routeLiftedU TD f conj s C₀) readers hreaders (routeMat C₀ f conj) A act
            (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) hsize code hr hrL
            (C₀.routeExpansion f conj rail table₀) (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
          (RW x).D z ∧ (routeLiftedU TD f conj s C₀).Reached Mo v₁.ρ col ∧
            ∃ (a : Fin (readers (tableEndLetter C₀.lo (RW x).ws v₁.node))) (b : Fin Pt.n),
              lastValue hs dl (((RW x).AL z).den (v₁.σ z)) =
                slotLegCode hs ⟨tableEndLetter C₀.lo (RW x).ws v₁.node, a⟩ ∧
              routeTransportDirv TD H s hTC f conj hcs hct hm₀ mate ML Pt readers hreaders (RW x).ws (RW x).AL
                (RW x).HoutL v₁ col z = b.castSucc ∧
              OkvLast (routeLiftedU TD f conj s C₀) readers hreaders Mo.blocks Pt.n
                (fun s' col' b' => ∃ μ, Rd.rd s' col' b' = some (some μ))
                (tableEndLetter C₀.lo (RW x).ws v₁.node) v₁.ρ col a b :=
  routeRuleT_of_rows TD f conj s laws C₀ A act readers hreaders hq code hr hrL Mo τ
    (C₀.routeExpansion f conj rail table₀) Asel Φ words op hop
    (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I couponOut) carries island RW W hsize trLabel
    (fun x v₁ col z => routeTransportDirv TD H s hTC f conj hcs hct hm₀ mate ML Pt readers hreaders (RW x).ws
      (RW x).AL (RW x).HoutL v₁ col z)
    (fun s' col' b' => ∃ μ, Rd.rd s' col' b' = some (some μ)) hs dl
    (routeTransport_rows TD H s hTC f conj hcs hct hm₀ hcanon mate I hI htable hcurT hQT code hr (hF' := hF') W ML
      couponLetters hFcup cups caps natural hletterT hcupL hcount hf hc hpos hrow (Pt := Pt) (Rd := Rd)
      (gateE := gateE) (idE := idE) hgateE hidE hreadT hSB hred hunlo hA hact hrL Asel hq RW hposR hτ hΦall hτΦ
      couponLettersL hact1 hcurL hYL)
    (fun x v₁ t hv p p' hn => by
      obtain ⟨e, he, -⟩ := (RW x).table hposR hpos hτ hΦall hτΦ couponLettersL hact1 v₁ hv hn
      obtain ⟨Y₀, N₀, hu, -⟩ := htable _ _ e he
      exact ⟨Y₀, N₀, hu⟩)
    (fun x v₁ t hv p p' hn z hz => by
      obtain ⟨_, -, -, -, hlet, -⟩ := (RW x).table hposR hpos hτ hΦall hτΦ couponLettersL hact1 v₁ hv hn
      exact hlet z hz)

end Route

end SymPlGH.Record.Direct
