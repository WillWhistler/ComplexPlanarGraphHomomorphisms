module

public import SymPlGH.Even.Direct.LabelledRouteKinds
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal
public import SymPlGH.Evaluation.Odd.Record.TwistRouteMembership
public import SymPlGH.Even.Direct.Route.RouteIslandCore
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeBank

/-!
# The even record routes of the labelled frame from their data at every even datum

Theorems 12.10 and 14.1 and Section 13, read in the labelled frame of Lemmas 14.34 and 14.37: the record of the route is
the lifted record of the compiled expression over a datum of the typed names, with the twisted resolutions
`(1 ⊗ A_t)^* Π_g (1 ⊗ A_t)` (`EvenDatumCore.evenLabelledRecordRoute`).

`LabelledRouteData D C` collects, at one even cyclic presentation, the inputs of that route that are not read off the
others: those of the untyped route (the S-unit ledger of the replay, the record field, the replay table and the replay
with its move identities at the prefixes, the even datum of the route with its expansion and node tables, the cuts of
the circles of the states with their program of the input, and the node representations at the respelled final states
over the words with the cuts), the datum of the typed names with its letter permutations (at which
every word node of the table is untwisted), its typed coupons, its twists and the lines of its selected words, the data
of the island cores at the lifts with a bank of the probe rows, the code legs of the typed datum with a physical frame
realizing the twisted resolutions, the kinds program of the text (Section 14), the support witness (Section 14),
the ledgers of the record field with the entry program (Section 14), and the ledger map and scale program of the scalar
(Lemmas 14.37 and 14.38).

Read off the others:
* the variables of the text (`routeTextArity`, `routeSelect`), the labels and their code (`textLabelCount`,
  `textLabelCode` of the typed datum), and the kinds of the variables at the lifts with the support condition
  (`labelledKindOf`, `labelledRecord_support`);
* the family of the labelled frame with its finitely many rays (`twPlanarFamily`,
  `twPlanarFamily_rays_finite_of_physical`);
* the membership of the record (`blockRecord_liftedTextRecord_mem`): the lifted record of the whole expression read on
  blocks is zero or a member (`liftRecord_mem_twPlanarFamily`, no reversed edge), and the block record of its marginal
  is a marginal of it (`blockRecord_marginal_mem`).

The route compiles the respelled final states with the readers at the cuts of their circles (Lemma 14.34:
`routeTerminalC`, `routeSelectC`, `labelledKindOfC`); the compiled expression has the scaled value of the state
(`routeCompileC_value`). So the route exists (`LabelledRouteData.nonempty`), and the data at every even datum with
finite raw type and a conjugation with roots gives the even cyclic evaluators at roots
(`evenCyclicEvaluatorsAtRoots_of_labelledData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Expr

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {G : Type} [Group G] {readers : Fin n → ℕ}

/-- **With no masked edge the labels are kept.** -/
alias twInvAt_false := SymPlGH.Evaluation.Odd.Record.Expr.twInvAt_unmasked

end SymPlGH.Evaluation.Odd.Record.Expr

namespace SymPlGH.Evaluation.Summation

open SymPlGH.Problem.CaiChen

variable {d D N m : ℕ} {P : SymPlGH.Statement.Presentation d}

/-- **The block record of a marginal is zero or a member when that of the record is** (Lemma 12.1;
`blockRecord_marginal`, `marginal_mem`): for injective decoders and a record vanishing off the blocks, the block record
of the marginal onto `sel` is the marginal of the block record onto the blocks of the selected variables. -/
theorem blockRecord_marginal_mem (family : ClosedRecordFamily P) (s : Fin N → ℕ)
    (β : ∀ j, Fin D → Option (Fin (s j) → Fin d)) (inj : ∀ j a a' x, β j a = some x → β j a' = some x → a = a')
    (sel : Fin m ↪ Fin N) (F : (Fin N → Fin D) → P.K) (support : ∀ z, F z ≠ 0 → ∀ j, ∃ x, β j (z j) = some x)
    (mem : blockRecord s β F = 0 ∨ blockRecord s β F ∈ family.functions (∑ j, s j)) :
    blockRecord (fun j => s (sel j)) (fun j => β (sel j)) (marginal sel F) = 0 ∨
      blockRecord (fun j => s (sel j)) (fun j => β (sel j)) (marginal sel F) ∈ family.functions (∑ j, s (sel j)) := by
  rw [funext (blockRecord_marginal inj sel F support)]
  rcases mem with h | h
  · left
    rw [h]
    funext t
    unfold marginal
    simp only [Pi.zero_apply, Finset.sum_const_zero]
  · exact Or.inr (marginal_mem family (blockSelect s sel) h)

end SymPlGH.Evaluation.Summation

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

/-! ## The membership of the labelled record -/

section Member

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V) (C : EvenDatumCore K' e names dimOf)

/-- **The labelled record lies in the family of the labelled frame on blocks** (Lemmas 14.34 and 14.35): the lifted
record of a closed expression of the route on any selection of labels, read on the blocks of the code legs of the kinds
of the selected labels at the lifts, is zero or a member of the scaled family of the labelled frame.
The lifted record of the whole expression on blocks is (`liftRecord_mem_twPlanarFamily` with no reversed edge:
every coupon type of the untyped datum at every right lift and every retyping is a planar map of the typed datum), and
the block record of its marginal is a marginal of it (`blockRecord_marginal_mem`). -/
theorem blockRecord_liftedTextRecord_mem (laws : (TD.datum f conj).Laws) {q : ℕ}
    (CL : RecordCodeLegs (TD.datum f conj) laws q) {A : Equiv.Perm V → Matrix (TD.datum f conj).Reg
      (TD.datum f conj).Reg L.K} {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    (hA : TwistLaws (TD.datum f conj) A act) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf TD s C) (readers : Fin (2 * names.length) → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d) (hrd : ∀ b, (TD.datum f conj).readerCount b ≤ d)
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignature C f conj) [] []) {m : ℕ}
    (sel : Fin m ↪ Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity E)) :
    blockRecord (fun j => CL.kindWidth ((routeLifted TD f conj s).liftKindAt 1 E (sel j)).kindIndex)
        (fun j => CL.kindBlocks code ((routeLifted TD f conj s).liftKindAt 1 E (sel j)).kindIndex)
        (liftedTextRecord TD s laws C (twistedResolution (TD.datum f conj) A) readers hreaders code E sel) = 0 ∨
      blockRecord (fun j => CL.kindWidth ((routeLifted TD f conj s).liftKindAt 1 E (sel j)).kindIndex)
          (fun j => CL.kindBlocks code ((routeLifted TD f conj s).liftKindAt 1 E (sel j)).kindIndex)
          (liftedTextRecord TD s laws C (twistedResolution (TD.datum f conj) A) readers hreaders code E sel) ∈
        (twPlanarFamily CL A act).scaled.functions
          (∑ j, CL.kindWidth ((routeLifted TD f conj s).liftKindAt 1 E (sel j)).kindIndex) := by
  have hr : ∀ a, readers a ≤ d := fun a => hreaders 1 a ▸ hrd _
  have h := liftRecord_mem_twPlanarFamily (TD.datum f conj) laws CL code (routeLifted TD f conj s) hrd hA
    (routeMat C f conj) readers hreaders
    (fun k ρ => routeLifted_holds_untyped TD f conj s laws CL (TwGens CL A act) C mate hf₀ hf φ hφ H ρ k)
    (fun a l l' => routeLifted_holds_retype TD f conj s laws CL (TwGens CL A act) C hf φ hφ H a l l') E
    (fun _ => false)
  simp only [SymPlGH.Evaluation.Odd.Record.Expr.twInvAt_false] at h
  have key : ∀ κ : Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity E) → LabShape (TD.datum f conj).letters,
      κ = (fun j => (routeLifted TD f conj s).liftKindAt 1 E j) →
      blockRecord (fun j => CL.legWidth (κ j)) (fun j => CL.atomBlock code (κ j))
          (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code
            fun ℓ => routeLiftRecord TD s laws C (twistedResolution (TD.datum f conj) A) readers hreaders 1 E ℓ) = 0 ∨
        blockRecord (fun j => CL.legWidth (κ j)) (fun j => CL.atomBlock code (κ j))
            (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code
              fun ℓ => routeLiftRecord TD s laws C (twistedResolution (TD.datum f conj) A) readers hreaders 1 E ℓ) ∈
          (twPlanarFamily CL A act).scaled.functions (∑ j, CL.legWidth (κ j)) := by
    rintro κ rfl
    exact h
  exact blockRecord_marginal_mem (twPlanarFamily CL A act).scaled
    (fun j => CL.kindWidth ((routeLifted TD f conj s).liftKindAt 1 E j).kindIndex)
    (fun j => CL.kindBlocks code ((routeLifted TD f conj s).liftKindAt 1 E j).kindIndex)
    (fun j => CL.atomBlock_injective code _) sel _
    (fun z hz j => (routeLifted TD f conj s).kindBlocks_liftKindAt_tupleRecord CL code readers hreaders hr 1 E _ z hz j)
    (key _ (funext fun j => (routeLifted TD f conj s).kindShape_kindIndex_liftKindAt 1 E j))

end Member

/-! ## The data of the labelled record route -/

/-- **The summed letters of the typed datum** (Lemma 14.37): the typed letters whose untyped letter, the name of
their typed name in their orientation, is a rail. -/
def railTyped (V : Type) [Fintype V] [DecidableEq V] (names : List ℕ) (rail : Letter → Bool)
    (b : Fin (2 * (typedNames V names).length)) : Bool :=
  rail ((Nat.unpair (untypedLetter b).1).1, (untypedLetter b).2)

/-- **The data of the even record route of the labelled frame** at one even cyclic presentation (Theorem 14.1 and
Lemmas 14.34 and 14.37): the inputs of the route that are not read off the others. -/
structure LabelledRouteData {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
    {period : ℕ} (Cy : FramedCyclicPresentation D period) where
  /-- The S-unit ledger of the replay (Lemma 14.37). -/
  d : ℕ
  [numberField : NumberField (Fld D d)]
  G : Type
  [group : CommGroup G]
  [torsion : Fintype (CommGroup.torsion G)]
  k : ℕ
  S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d)))
  embedding : ScalarLedger G k →* S.unit (Fld D d)
  finiteS : S.Finite
  faithful : Function.Injective embedding
  /-- The record field and the map of the field of the datum into it. -/
  L : ExactFieldPresentation
  ι : D.presentation.field.K →ₐ[ℚ] L.K
  [starRing : StarRing L.K]
  /-- The replay table and the replay with its move identities at the prefixes (Lemma 14.34). -/
  T : ReplayTable L.K
  shoreBit : Input D → ℕ → Bool
  design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits
  moves : PrefixMoves S embedding ι.toRingHom T shoreBit design
  /-- The even datum of the route (Lemmas 14.24, 14.34, 14.32 and 14.37) on the names of the table. -/
  K' : Type
  [fieldK' : Field K']
  e : K' →+* ℂ
  names : List ℕ
  C : EvenDatumCore K' e names T.alphabet.dim
  old : ∀ x ∈ T.oldLetters, x ∈ names
  f : ℂ → L.K
  conj : L.K →+* L.K
  hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z
  hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)
  /-- The rail letters (Lemma 14.37): the letters of the physical strands, at whose words the expansion
  leaves the genuine caps unread. -/
  rail : Letter → Bool
  /-- The expansion of the table coupons, the node tables and the island constants (Lemmas 14.34 and 14.37). -/
  table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))
  NT : NodeTables (C.datum f conj).signature
  islandScale : WordProgram → SymPlGH.Record.Direct.Expr → L.K
  /-- **The cuts of the circles of the states** (Lemma 14.34: a circle has its start at a cut, read directly on
  the indicated letter), those of the respelled final state of an input computed by a program of the input (Lemma 14.38:
  the variables of the record, the starts at the cuts included, are constructed in time polynomial in the input), each
  a letter of its word at the respelled final states. -/
  cutsOf : MacroState → List (ℕ × ℕ)
  cutsP : Program (Input D) (List (ℕ × ℕ)) (InputBits D)
    (listBitEncoding (prodBitEncoding CompileProg.NB CompileProg.NB))
  cutsP_eq : ∀ x, cutsP.run x = cutsOf (respellState (design.replay.run x).1)
  hcuts : ∀ x, ∀ c ∈ cutsOf (respellState (design.replay.run x).1),
    c.2 < ((respellState (design.replay.run x).1).1.1.word c.1).length
  /-- **The node representations at the terminal states** (Section 14), over the words with the cuts. -/
  reps : ∀ x, let p := respellState (design.replay.run x).1; TerminalState T p → ∀ v ∈ p.1.2.2,
    NodeRep (dim := (C.datum f conj).letterDim) (mat := (C.datum f conj).signatureMat)
      (X := C.routeExpansion f conj rail table)
      (ws := compressWords (drawingProgCut fun _ => cutsOf p) drawingAddr p)
      (D := T.alphabet.dim) (addr := drawingAddr p) v.2
      (nodeExpr NT T p.1.1 (compressWords (drawingProgCut fun _ => cutsOf p) drawingAddr p) (drawingAddr p)
        (drawingRa p) v)
      fun col => nodeScale T islandScale p.1.1 v * vertexTensor T.alphabet p.1.1 (macroWord p.1) col v
  /-- **The datum of the typed names** (Lemma 14.34) in the same record field, with the permutations of the
  letters (inverse at the mate), the typed coupons of the untyped datum, and the twists with their laws. -/
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  TD : EvenDatumCore K' e (typedNames V names) (typedDimOf T.alphabet.dim)
  hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z
  s : Letter → Equiv.Perm V
  mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹
  /-- **A physical strand has permutation identity** (Lemma 14.34): the letter of the strand of either shore has the
  trivial permutation, and so has its dual by the mate law. -/
  strand_rail : ∀ sh, s (T.L.strand sh, true) = 1
  /-- **The rails are closed under the dual** (Theorem 14.1). -/
  rail_dual : ∀ x : Letter, rail (dualLetter x) = rail x
  /-- **A summed letter is a rail** (Lemma 14.37): the typed copy at a lift of the datum letter of a letter is summed
  only when the letter is a rail. -/
  summed_rail : ∀ (m : Equiv.Perm V) (x : Letter),
    railTyped V names rail ((routeLifted TD f conj s).lo m (C.lo x)) = true → rail x = true
  /-- **The sorts of a rail are fixed by the lifts and the dual** (Lemmas 14.34 and 14.32: the pointed code of the shore
  reads the rail and its dual at every lift). -/
  lift_sorts : ∀ x : Letter, rail x = true → ∀ v w : Equiv.Perm V,
    (TD.datum f conj).letterSort ((routeLifted TD f conj s).lo v (C.lo x)) =
        (TD.datum f conj).letterSort ((routeLifted TD f conj s).lo w (C.lo x)) ∧
      (TD.datum f conj).letterSort ((routeLifted TD f conj s).lo v (C.lo (dualLetter x))) =
        (TD.datum f conj).letterSort ((routeLifted TD f conj s).lo w (C.lo x))
  /-- **Every word node is untwisted at the typed letters**: every entry of the table of the route has input and
  output words of one permutation of the typed names; the twisted coupons of the route are its occurrences. -/
  untwisted : ∀ (l : ℕ) (u v : Word) (e' : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)),
    table l u v = some e' → SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLifted TD f conj s).σ e'
  datumMap : K' →+* L.K
  datumMap_embedding : ∀ x, L.complexEmbedding (datumMap x) = e x
  typedCoupons : TypedCouponsOf TD s C
  A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K
  act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms
  hA : TwistLaws (TD.datum f conj) A act
  /-- **The lines of the selected words of the typed datum** (Lemmas 14.32 and 14.37): its Morita lines, the
  lines with multiplicities of every selected word and the word lines of the partial bijections, which on words of line
  letters are the lines with multiplicities at their only index, with the same norms. -/
  lines : MoritaLines (TD.datum f conj) (TD.datum_laws hfT hc)
  multLines : MultLines lines lines.size_pos
  wordLines : WordLines lines
  wordLines_mline : ∀ sw : SelWord (TD.datum f conj), (∀ x ∈ sw, lines.isLine x.1) →
    ∀ (b c : Fin lines.blocks) (ι : lines.MIdx sw b c),
      (∀ j k, wordLines.line sw b c j k = lines.mline lines.size_pos sw b c ι j k) ∧
        wordLines.norm sw c = multLines.norm sw b c ι
  /-- **The data of the island cores at the lifts** (Lemma 14.37): the label tests, the gate family of the strips
  with its laws at the lifts, the strip entries as read gates, the entries of the table forced at the typed datum and
  determined by their datum words, the closure, local and leaf entries, the bound of the ports and the words of the
  leaves of the island cores at the final states of the replay, respelled (`respellState`, Lemma 14.34). -/
  island : RouteIslandC C TD f conj s (TD.datum_laws hfT hc) A lines rail table T NT
    {p | ∃ x, p = respellState (design.replay.run x).1}
  /-- **A bank of the probe rows of the typed datum at every bound of the input words** (Lemma 14.37). -/
  probeRowBank : ∀ N, ProbeRowBank multLines N
  /-- The readers of the typed letters of an untyped letter, the same at every lift. -/
  readers : Fin (2 * names.length) → ℕ
  hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a
  /-- **The code legs of the typed datum and a physical frame realizing the twisted resolutions** (Lemma 14.34 and
  Section 13): code legs with a physical frame, its closure, its top wiring, finitely many rays of diagrams at every
  boundary, and the realization of the labelled twisted resolutions. -/
  frameQ : ℕ
  CL : RecordCodeLegs (TD.datum f conj) (TD.datum_laws hfT hc) frameQ
  frameQ_pos : 0 < frameQ
  parts : ∃ PF : PhysicalFrame (TD.datum f conj) frameQ,
      PhysicalClosure PF (TD.datum_laws hfT hc) CL ∧ TopWiring PF ∧
        (∀ (u w : SymPlGH.Evaluation.Odd.Record.Shape (TD.datum f conj).letters) (a : PF.Attach u)
          (b : PF.Attach w),
          (projectiveRay ℂ '' Set.range
            (PF.B.read' : Diagram PF.B.Gen (PF.physWord u a) (PF.physWord w b) → _)).Finite) ∧
        TwistClosure CL A act PF
  /-- **The program of the kinds of the variables of the text at the lifts** (Lemma 14.35; `labelledKindOf`). -/
  kindProgram : Program (Input D) (List (Fin ((TD.datum f conj).letters + 1))) (InputBits D)
    (listBitEncoding (finBitEncoding ((TD.datum f conj).letters + 1)))
  kindProgram_eq : ∀ x, kindProgram.run x =
    List.ofFn (labelledKindOfC TD s C T rail table NT cutsOf (respellState (design.replay.run x).1))
  /-- **The support witness program on the slot images of the labels** (Lemma 14.36). -/
  witness : Program (Input D) (List Unit × List (List (Fin frameQ))) (InputBits D)
    (physicalTypeSearchSourceEncoding frameQ)
  witness_sound : ∀ x : Input D,
    IsSupportWitness L
      (blockRecord
        (fun j => CL.kindWidth
          (labelledKindOfC TD s C T rail table NT cutsOf (respellState (design.replay.run x).1) j))
        (fun j => CL.kindBlocks (textLabelCode (TD.datum f conj))
          (labelledKindOfC TD s C T rail table NT cutsOf (respellState (design.replay.run x).1) j))
        (liftedTextRecord TD s (TD.datum_laws hfT hc) C (twistedResolution (TD.datum f conj) A) readers hreaders
          (textLabelCode (TD.datum f conj))
          (C.routeTerminalC f conj T rail table NT cutsOf (respellState (design.replay.run x).1))
          (C.routeSelectC f conj T rail table NT cutsOf (respellState (design.replay.run x).1)))) (witness.run x)
  /-- **The ledgers of the record field** (Lemma 14.37). -/
  [recordNumberField : NumberField L.K]
  ledgerGroup : Type
  [ledgerCommGroup : CommGroup ledgerGroup]
  [ledgerTorsion : Fintype (CommGroup.torsion ledgerGroup)]
  ledgerRank : ℕ
  units : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 L.K))
  units_finite : units.Finite
  ledgerEmbedding : ScalarLedger ledgerGroup ledgerRank →* units.unit L.K
  ledger_faithful : Function.Injective ledgerEmbedding
  /-- **The entry program of the labelled record on the variables of the text, as ledgers** (Section 14). -/
  entry : Program (RecordEntryQuery (Input D) (textLabelCount (TD.datum f conj)))
    (Option (ScalarLedger ledgerGroup ledgerRank))
    (recordEntryQueryBits (InputBits D)) (optionBitEncoding (scalarLedgerBits ledgerGroup ledgerRank))
  entry_eq : ∀ (x : Input D)
    (z : Fin (C.routeTextArityC f conj T rail table NT cutsOf (respellState (design.replay.run x).1)) →
      Fin (textLabelCount (TD.datum f conj))),
    probeCoordinateValue ((units.unit L.K).subtype.comp ledgerEmbedding) (entry.run (x, List.ofFn z)) =
      liftedTextRecord TD s (TD.datum_laws hfT hc) C (twistedResolution (TD.datum f conj) A) readers hreaders
        (textLabelCode (TD.datum f conj))
        (C.routeTerminalC f conj T rail table NT cutsOf (respellState (design.replay.run x).1))
        (C.routeSelectC f conj T rail table NT cutsOf (respellState (design.replay.run x).1)) z
  /-- **The ledger map and the scale program** (Lemmas 14.37 and 14.38). -/
  φ : ScalarLedger G k →* ScalarLedger ledgerGroup ledgerRank
  φ_val : ∀ l, ((ledgerEmbedding (φ l)).val : L.K) = ι ((embedding l).val : Fld D d)
  scale : Program (Input D) (ScalarLedger ledgerGroup ledgerRank) (InputBits D)
    (scalarLedgerBits ledgerGroup ledgerRank)
  scale_val : ∀ x, EvenDatumCore.routeScale T islandScale (respellState (design.replay.run x).1) =
    ((ledgerEmbedding (scale.run x)).val : L.K)

namespace LabelledRouteData

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {period : ℕ} {Cy : FramedCyclicPresentation D period}

attribute [local instance] LabelledRouteData.numberField LabelledRouteData.group LabelledRouteData.torsion
  LabelledRouteData.starRing LabelledRouteData.fieldK' LabelledRouteData.fintypeV LabelledRouteData.decEqV
  LabelledRouteData.recordNumberField LabelledRouteData.ledgerCommGroup LabelledRouteData.ledgerTorsion

/-- The readers of the untyped letters fit in the labels of the typed datum. -/
theorem readers_le (I : LabelledRouteData D Cy) (a : Fin (2 * I.names.length)) :
    I.readers a ≤ textLabelCount (I.TD.datum I.f I.conj) :=
  I.hreaders 1 a ▸ readerCount_le_textLabelCount _ _

/-- **The compiled expression with the readers at the cuts has the scaled value of the state** at the respelled
terminal states (Lemma 14.34, `routeCompileC_value`). -/
theorem routeTerminalC_value (I : LabelledRouteData D Cy) (x : Input D)
    (t' : TerminalState I.T (respellState (I.design.replay.run x).1)) :
    SymPlGH.Evaluation.Odd.Record.Expr.value (I.C.datum I.f I.conj).letterDim (I.C.datum I.f I.conj).signatureMat
        (I.C.routeTerminalC I.f I.conj I.T I.rail I.table I.NT I.cutsOf (respellState (I.design.replay.run x).1))
        () () =
      EvenDatumCore.routeScale I.T I.islandScale (respellState (I.design.replay.run x).1) *
        stateDenote I.T.alphabet (respellState (I.design.replay.run x).1) :=
  (I.C.routeCompileC_value (fun _ => I.cutsOf (respellState (I.design.replay.run x).1)) I.T I.hf rfl I.old I.rail
    I.table I.NT I.islandScale t' (I.hcuts x) (I.reps x t')).choose_spec.2

/-- **The even record route of the labelled frame from its data** (Lemma 14.38): the variables of
the text with the readers
at the cuts, their labels, their kinds at the lifts with the support condition, and the family of the labelled frame
with its rays and the membership of the record are read off the compiled expression, the typed datum and the frame
parts. -/
theorem nonempty (I : LabelledRouteData D Cy) : Nonempty (EvenRecordRoute D Cy) := by
  obtain ⟨PF, closure, top, raysFinite, twist⟩ := I.parts
  exact ⟨EvenDatumCore.evenLabelledRecordRoute I.d I.G I.k I.S I.embedding I.finiteS I.faithful I.L I.ι I.T
    I.shoreBit I.design I.moves I.C I.f I.conj I.hc I.islandScale
    (I.C.routeTerminalC I.f I.conj I.T I.rail I.table I.NT I.cutsOf) I.routeTerminalC_value I.TD I.hfT I.s
    I.hA I.readers I.hreaders (I.C.routeTextArityC I.f I.conj I.T I.rail I.table I.NT I.cutsOf)
    (I.C.routeSelectC I.f I.conj I.T I.rail I.table I.NT I.cutsOf)
    (textLabelCount (I.TD.datum I.f I.conj)) (textLabelCount_pos _) (textLabelCode _) I.readers_le I.frameQ
    I.frameQ_pos ((I.TD.datum I.f I.conj).letters + 1) I.CL.kindWidth (I.CL.kindBlocks (textLabelCode _))
    (fun κ => I.CL.atomBlock_injective (textLabelCode _) (SymPlGH.Evaluation.Odd.Record.Expr.kindShape κ))
    (fun x => labelledKindOfC I.TD I.s I.C I.T I.rail I.table I.NT I.cutsOf (respellState (I.design.replay.run x).1))
    I.kindProgram
    I.kindProgram_eq
    (fun x z hz j => labelledRecord_supportC I.TD I.s I.C I.T I.rail I.table I.NT I.cutsOf _ I.CL _ I.readers
      I.hreaders (textLabelCode _) I.readers_le (respellState (I.design.replay.run x).1) z hz j)
    (twPlanarFamily I.CL I.A I.act) (fun n => twPlanarFamily_rays_finite_of_physical closure top raysFinite twist n)
    (fun x => blockRecord_liftedTextRecord_mem I.TD I.s I.C _ I.CL I.hA I.mate I.hf I.hfT I.datumMap
      I.datumMap_embedding I.typedCoupons I.readers I.hreaders (textLabelCode _) (readerCount_le_textLabelCount _)
      (I.C.routeTerminalC I.f I.conj I.T I.rail I.table I.NT I.cutsOf (respellState (I.design.replay.run x).1))
      (I.C.routeSelectC I.f I.conj I.T I.rail I.table I.NT I.cutsOf (respellState (I.design.replay.run x).1)))
    I.witness I.witness_sound I.ledgerGroup I.ledgerRank I.units I.units_finite I.ledgerEmbedding
    I.ledger_faithful I.entry I.entry_eq I.φ I.φ_val I.scale I.scale_val⟩

end LabelledRouteData

/-- **The routes theorem in the labelled frame** (Lemma 14.38): the data of the labelled record
route at every even datum
with finite raw type and a conjugation with roots gives the input `routes` of
`evenCyclicEvaluatorsAtRoots_of_routes`. -/
theorem routes_of_labelledData
    (data : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        C.HasFiniteRawType → D.ConjugationRoots → 0 < q ∧ Nonempty (LabelledRouteData D C)) :
    ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        C.HasFiniteRawType → D.ConjugationRoots → 0 < q ∧ Nonempty (EvenRecordRoute D C) := by
  intro q P R D period C even raw roots
  obtain ⟨hq, ⟨I⟩⟩ := data C even raw roots
  exact ⟨hq, I.nonempty⟩

/-- **The even cyclic evaluators at roots from the data of the labelled record route** (Section 14). -/
theorem evenCyclicEvaluatorsAtRoots_of_labelledData
    (data : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        C.HasFiniteRawType → D.ConjugationRoots → 0 < q ∧ Nonempty (LabelledRouteData D C)) :
    SymPlGH.Evaluation.Sorted.EvenCyclicEvaluatorsAtRoots :=
  evenCyclicEvaluatorsAtRoots_of_routes (routes_of_labelledData data)

end SymPlGH.Record.Direct
