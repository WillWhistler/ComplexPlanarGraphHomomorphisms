module

public import SymPlGH.Even.Direct.Even.EvenRouteAssembly
public import SymPlGH.Even.Direct.Even.EvenRouteTableNatural
public import SymPlGH.Even.Direct.ActualTable
public import SymPlGH.Even.Direct.Table.TableCodeFamily
public import SymPlGH.Even.Direct.Seed.SeedEntrance
public import SymPlGH.Even.Direct.Table.TableWordFolds
public import SymPlGH.Even.Direct.EntranceTableLetters
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalCompressed
public import SymPlGH.Even.Direct.TransportSel
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalWordNodes
public import SymPlGH.Even.Direct.Compile.CompileDatum
public import SymPlGH.Even.Direct.Table.TableFolds
public import SymPlGH.Even.Direct.Route.RouteListOne
public import SymPlGH.Evaluation.Odd.Record.TransportRead

/-!
# The table side of the even record route

Theorem 14.1 (the replay table, its letters realised at boundaries fixing shores and charges, its passages),
Lemma 14.20 (the entrance coupons, the letters of the encoding), Section 14 (the folded extraction),
Lemmas 14.24, 14.34, 14.35 and 14.32 (the codes, the readers, the natural gates),
Lemmas 14.34 and 14.37 (the coupons of the
expression), Lemma 14.38 (the route).

`EvenTableSide D …` collects what the replay table of the datum `D` supplies to the even record
route and to its evaluator, over one exact record field `L` (the field of the datum mapped into it, a
conjugation, and the square roots of the Gram multipliers and of `q` in it):

* the replay table `T` over `L.K`, realised by actual placed gadgets (`ReplayTable.ActualFor`) on the
  letters of the entrance keys (`EntranceTableKey`): the physical word, the currents and the isometric
  coordinates of every old letter are those of its key (`exists_entranceTableLetters`), and the code
  blocks of the table are the code blocks of the keys (`codeBlockOf`);
* the record datum of the route from the carriers of its names (`EvenDatumCore.ofNames`), the names
  containing the old letters; every name passes the local codes by the blocks of the table at its letter
  (`EvenTableLetters.NameIdentified`), and a typed letter `(x, λ)` of the typed datum passes a global code by the
  table block of its local code at `x` (`EvenTableLetters.typedDatum_identified`, Lemma 13.25);
* the list-`1` expressions of the table, the strips as folds of their letter coupons and the transports as transport
  reads: the fold of the letter transports, then the bounded read of the new current Lemma 14.37;
* the node tables of the compilation with their representations (Section 14);
* the entrance coupons (Lemma 14.20), the folded extraction (Section 14).

`EvenTableSide` is the target of the table assembly; its fields are the statements the table proves. The laws of the
evaluator, the forcing of the entries, the naturality of their coupons and the selections at their nodes, are those of
the typed datum Lemmas 13.19, 13.25 and 13.27: a passage through a carry letter has the twist of the letter at the
untyped datum, and the record reads every word node at its lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted SymPlGH.GHStatement FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {Lm : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Tm : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData Lm) (DR : NativeBankShoreData Tm)
  (Ce : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The table side of the even record route** (for Lemma 14.13): the replay table over the record
field, realised by actual placed gadgets on the entrance keys,
the record datum of its names, the list-`1` expressions, the node tables, the entrance coupons and the
folded extraction, with their laws. -/
structure EvenTableSide where
  /-- The record field, with the field of the datum, a star and a conjugation. -/
  L : ExactFieldPresentation
  starRing : StarRing L.K
  ι : D.presentation.field.K →ₐ[ℚ] L.K
  ι_emb : ∀ z, L.complexEmbedding (ι z) = D.presentation.field.complexEmbedding z
  star_emb : ∀ z, L.complexEmbedding (@star L.K starRing.toStar z) = star (L.complexEmbedding z)
  /-- A square root of `q` in the record field (for Lemma 14.13). -/
  sqrtQ : L.K
  sqrtQ_sq : sqrtQ ^ 2 = (q : L.K)
  /-- The replay table. -/
  T : @ReplayTable L.K _ starRing
  /-- The letters of the table and their keys: an old letter is the number of its key. -/
  keyOf : ℕ → EntranceTableKey D period phasePeriod DL DR
  oldLetters_keys : ∀ x ∈ T.oldLetters, tableLetterIndex D DL DR (keyOf x) = x
  /-- The actual data of the letters, the coupon types and the codes. -/
  fine : ℕ → List Bool
  embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K
  current : ℕ → List D.residuePalette.PortCurrent
  couponType : ℕ → Word × Word
  codeWord : ℕ → List Bool
  codeCurrent : ℕ → List D.residuePalette.PortCurrent
  codeEmbed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K
  actual : @ReplayTable.ActualFor _ _ D.residuePalette L.K _ starRing ι.toRingHom T fine embed current couponType
    codeWord codeCurrent codeEmbed
  /-- The physical word and the currents of an old letter are those of the packet of its key. -/
  fine_key : ∀ x ∈ T.oldLetters, fine x = List.ofFn (entranceTableSegment D DL DR Ce (keyOf x)).word
  current_key : ∀ x ∈ T.oldLetters, current x = List.ofFn (entranceTableSegment D DL DR Ce (keyOf x)).currents
  /-- The names of the record datum contain the old letters. -/
  names : List ℕ
  old : ∀ x ∈ T.oldLetters, x ∈ names
  /-- The record datum of the route. -/
  C : EvenDatumCore L.K L.complexEmbedding names (@ReplayTable.alphabet L.K _ starRing T).dim
  /-- The section of the complex embedding on the entries of the datum and the conjugation. -/
  f : ℂ → L.K
  conj : L.K →+* L.K
  hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z
  hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)
  /-- The list-`1` expressions of the table (for Lemma 14.13). -/
  table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))
  /-- The transports (for Lemma 14.13): the label of the list-`1` transport, the current `tr x M` after passing the
  letter `x`, the coupon of the one-letter transport `[x, M] → [tr x M, x]`, and the table entry at a word
  `X` of old letters with a current `M` of the class `cur` entering on the right, its running currents off the rails,
  the transport read: the fold of the letter transports, then the bounded read of the new current. -/
  transportLabel : ℕ
  tr : Letter → ℕ → ℕ
  tp : Letter → ℕ → Fin (C.datum f conj).signature.coupons
  tin : ∀ x M, (C.datum f conj).signature.input (tp x M) = [C.lo x, C.lo (M, false)]
  tout : ∀ x M, (C.datum f conj).signature.output (tp x M) = [C.lo (tr x M, false), C.lo x]
  /-- The rail letters (for Lemma 14.13): the letters of the physical strands. -/
  rail : Letter → Bool
  /-- The currents a transport starts from (Section 14: a transport carries a current, a member of a bank). -/
  cur : ℕ → Prop
  transportTable : ∀ (X : Word) (M : ℕ), TransportGuard tr T.oldLetters rail X M → cur M →
    table transportLabel (X ++ [(M, false)]) ((trW tr X M, false) :: X) =
      some (castSource List.map_append.symm
        (transportRead C.lo (fun M => C.lo (M, false)) tr tp tin tout X M))
  /-- Every entry of the table at the transport label is the transport read at a transport shape `Y N → N' Y`. -/
  transportTableShape : TransportTableRead (C.routeExpansion f conj rail table) (fun N => C.lo (N, false)) tr tp tin
    tout transportLabel
  /-- The node tables of the compilation and the representation of every node of a terminal state by its
  expression; an island owner is read through its recipe, with node scale `1` (Lemmas 14.34 and 14.37). The
  representation holds at the states whose occurrences sit at the listed types of their labels
  (Theorem 14.1), whose owners are typed on their ports, and whose list-`1` coupons sit at the shapes of the
  table: transports from `X M` to `N' X` over old words from currents of the class `cur`, COPY on words of the rail
  letters `rail`, strips at `stripShape`, the coupons of the island cores at the types `coreShape` of their labels
  (Lemma 14.37), whose charts, of list `1`, sit at listed types of their labels, and whose tables of list `1` in the
  owners read their fresh outputs on pieces of one letter (Lemma 14.34). -/
  NT : NodeTables (C.datum f conj).signature
  types : ℕ → List (Word × Word)
  occLabels : List ℕ
  stripShape : Bool → Word → Word → Prop
  coreShape : ℕ → Word × Word → Prop
  reps : ∀ p, @TerminalState L.K _ starRing T p → p.TypedOccurrences NT.listOne types →
    (∀ c ∈ macroTypedCoupons p.1, NT.listOne c.1 = false → c.1 ∈ occLabels) → p.1.OwnersTyped →
    @MacroState.ListOneShaped L.K _ starRing T transportLabel tr rail stripShape coreShape cur p →
    (∀ c ∈ macroTypedCoupons p.1, ∀ s, c.1 ∈ T.charts s → c.2 ∈ types c.1) →
    FreshPiecesOne NT (compressWords drawingProg drawingAddr p) (drawingRa p) p.1 → ∀ v ∈ p.1.2.2,
    NodeRep (dim := (C.datum f conj).letterDim) (mat := (C.datum f conj).signatureMat)
      (X := C.routeExpansion f conj rail table) (ws := compressWords drawingProg drawingAddr p)
      (D := (@ReplayTable.alphabet L.K _ starRing T).dim) (addr := drawingAddr p) v.2
      (@nodeExpr _ _ L.K _ starRing NT T p.1.1 (compressWords drawingProg drawingAddr p) (drawingAddr p)
        (drawingRa p) v)
      fun col => @nodeScale L.K _ starRing T (fun _ _ => 1) p.1.1 v *
        vertexTensor (@ReplayTable.alphabet L.K _ starRing T) p.1.1 (macroWord p.1) col v
  /-- The entrance coupons Lemmas 14.20 and 14.13. -/
  block : ℕ → ℕ → D.presentation.field.K
  field : Bool → ℕ → ℕ → D.presentation.field.K
  entrance : @EntranceCoupons L.K _ starRing T _ _ ι.toRingHom block field
  /-- The folded extraction (for Lemma 14.13). -/
  folded : @ReplayTable.FoldedExtraction L.K _ starRing T

end SymPlGH.Record.Direct
