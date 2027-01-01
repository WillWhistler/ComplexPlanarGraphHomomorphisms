module

public import SymPlGH.Paper.Section14PlusColourRule3Key
public import SymPlGH.Paper.Section14PlusColourKeyValOn

/-!
# The readers of the caps of the pairings of the keys avoid the colour turns, at a closed text (proof of Lemma 14.36)

As `Section14PlusColourRule3Key`, at a closed text `t : ClosedTextOn X ws c` of any compressed expression `c` over the
program `ws` of the record, with the colour turns of `c` (`plusColourCqOn`):

* `plusColourCoords_false_of_kind_on`: a label of the closed expression whose reader reads a letter of `Y Y^∨` is off the
  colour turns;
* `plusKey_close_colourFree_on`, `plusKey_rotate_colourFree_on`: the readers of the cap of a pairing at a key are off
  the colour turns;
* `plusKeyDiscSumOn_close_val`, `plusKeyDiscSumOn_rotate_val`: the values of the keys at the pairings with the colour
  summands summed, in the form of Rule 3.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth


/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The word program of the expansion of a record, at the program of the record. -/
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a text of `c` over the program of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ((concreteCat X).plusProgram (Record.program r₀)) c

/-- **The coordinates of the colour turns of a closed text**: those of its compressed expression `c` over its word
program, for the colour letters of the program of the record. -/
abbrev plusColourCqOn : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → ClosedTextOn X ws c →
    ℕ → Bool :=
  fun r₀ {ws c} _ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ws c

/-- At the closed text of the expansion of a record, the colour turns are those of `runText`. -/
theorem plusColourCqOn_toOn (r₀ : Record) (t : PlusClosedText X Cp r₀) :
    plusColourCqOn X r₀ t.toOn =
      plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program (runWs X Cp r₀) (runText X Cp r₀) :=
  rfl

set_option maxHeartbeats 4000000 in
/-- **A label of the closed expression whose reader reads a letter of `Y Y^∨` is off the colour turns**, `Y` a listed
string of old letters. -/
theorem plusColourCoords_false_of_kind_on
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record} (t : ClosedTextOn X (𝐰𝐬 r₀) c) {Y : Word}
    (hl : (concreteCat X).Listed (Y ++ dualStr (𝐊 r₀) Y)) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) {j : ℕ}
    {a : Fin (𝐔).letters} (ha : a ∈ (Y ++ dualStr (𝐊 r₀) Y).map 𝐥𝐨) (hk : (Expr.kindIdx t.E).getD j 0 = a.succ) :
    (𝐜𝐪 r₀) j = false := by
  by_contra hc
  obtain ⟨a', ha', hc'⟩ := plusColourCoords_kind (Cat := concreteCat X) (r := r₀) (plusCatalogue_lettersApart X _ _)
    (plusCatalogue_wordsListed X _ _ r₀.program) t.hE (Bool.eq_true_of_not_eq_false hc)
  have e : a' = a := Fin.succ_injective _ (ha'.symm.trans hk)
  subst e
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rw [plus_colF_old X (hl b hb) (old_of_mem_pair X hold r₀ hb)] at hc'
  cases hc'

set_option maxHeartbeats 4000000 in
/-- **The readers of the cap of a pairing of a closing at a key are off the colour turns** (Lemma 14.36, the colour
summands): at a key whose disc is the pairing `.pairing da Lw Y Rw pp` of the cap of the port `qp`, `Y` of old letters,
and whose disc stands in the closed expression, the expression of the key is the expansion `eD` of `da` followed by the
read cap of the word of the port; no reader slot of the cap lies at a colour turn; and with the readers at the colour
turns replaced by identities, the expression of the key is that of the pairing at `eD` with its readers at the shifted
colour turns replaced. -/
theorem plusKey_close_colourFree_on
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record} {t : ClosedTextOn X (𝐰𝐬 r₀) c} {k : PlusDiscKey X}
    (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))} {qp : ℕ × Bool}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hpp : pp.expr = .cap qp) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    (d : PlusDiscAtDataOn X r₀ t) (hd : d.Valid hidt k) :
    ∃ (u : List (Fin (𝐔).letters))
      (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (𝐰𝐬 r₀) qp) ++
        portWordAt (𝐰𝐬 r₀) qp).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))) (pD : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) ∧
        (⟨d.u, d.v, d.e⟩ : Σ u v, Expr (𝐔).signature u v) =
          ⟨u, _, closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (𝐰𝐬 r₀) qp) eD⟩ ∧
        (∀ i ∈ readSlots (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
            (Expr.tensor (readCap 𝐥𝐨 (letterCapOf 𝐥𝐨 (𝐡𝐝)) (portWordAt (𝐰𝐬 r₀) qp))
              (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))),
          (𝐜𝐪 r₀) (i + (1 + Expr.arity eD) + d.o) = false) ∧
        (⟨d.u, d.v, dropReads (fun i => (𝐜𝐪 r₀) (i + d.o)) d.e⟩ : Σ u v, Expr (𝐔).signature u v) =
          ⟨u, _, closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (𝐰𝐬 r₀) qp)
            (dropReads (fun i => (𝐜𝐪 r₀) (i + 1 + d.o)) eD)⟩ := by
  have hcap : ∀ w, (plusX X (routeTyping X) (concExtra X)).cap w = some (readCap 𝐥𝐨 (letterCapOf 𝐥𝐨 (𝐡𝐝)) w) :=
    fun w => congrArg some (wordCapAt_noRail w)
  have he := hd.1
  change CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
    (flatten (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) = _ at he
  rw [hk] at hdk hv he
  obtain ⟨hvd, hfr, -, hsrc, -⟩ := hv
  have hL : (concreteCat X).Listed Lw := hdk.2 Lw (by simp [Disc.term, Term.idents])
  have hR : (concreteCat X).Listed Rw := hdk.2 Rw (by simp [Disc.term, Term.idents])
  have hpl : (concreteCat X).Listed (Y ++ dualStr (𝐊 r₀) Y) := by
    have := (hdk.1 pp (by simp [Disc.term, Term.parts])).2.1
    rw [show pp.src = Y ++ dualStr (𝐊 r₀) Y from hsrc] at this
    exact this
  have hdd : PartsDen (concreteCat X) r₀.program (da.term (𝐊 r₀)) := (partsDen_comp_iff.mp hdk).1
  change CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r₀.program)
      (.comp (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀)))
        (.tensor (flatten (concreteCat X) r₀.program (.ident Lw))
          (.tensor pp.expr (flatten (concreteCat X) r₀.program (.ident Rw))))) = _ at he
  rw [hpp] at he
  obtain ⟨u, eD, pD, hD, hE⟩ := expandVars_closePairing (concreteCat X) r₀.program (𝐡𝐝) hcap _ Lw Rw hL hR qp he
  obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h hdd hvd
  have hx := congrArg (fun x : (Σ u v, Expr (𝐔).signature u v) × List ℕ => x.1.2.1) (Option.some.inj (h₀.symm.trans hD))
  simp only [hfr, List.map_append, List.append_assoc] at hx
  have hmid : (Y ++ dualStr (𝐊 r₀) Y).map 𝐥𝐨 =
      (WordNode.dualWord (portWordAt (𝐰𝐬 r₀) qp) ++ portWordAt (𝐰𝐬 r₀) qp).map 𝐥𝐨 := by
    have h1 := List.append_cancel_left hx
    simp only [← List.append_assoc] at h1
    have h2 := List.append_cancel_right h1
    rw [List.map_append, List.map_append]
    exact h2
  have hdisc := DiscAt.kindIdx_getD hd.2
  have hkE := congrArg (fun x : Σ u v, Expr (𝐔).signature u v => Expr.kindIdx x.2.2) hE
  have haE := congrArg (fun x : Σ u v, Expr (𝐔).signature u v => Expr.arity x.2.2) hE
  simp only at hkE haE
  have hfree : ∀ i ∈ readSlots (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
      (Expr.tensor (readCap 𝐥𝐨 (letterCapOf 𝐥𝐨 (𝐡𝐝)) (portWordAt (𝐰𝐬 r₀) qp))
        (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))), (𝐜𝐪 r₀) (i + (1 + Expr.arity eD) + d.o) = false := by
    intro i hi
    obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨a, ha, hka⟩ := kindIdx_of_readSlots_getElem? _ hk0
    have haw : a ∈ (Y ++ dualStr (𝐊 r₀) Y).map 𝐥𝐨 := by
      rw [hmid, ← readLetters_closeTail (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨)]
      exact List.mem_of_getElem? ha
    have hlt : i + (1 + Expr.arity eD) < Expr.arity d.e := by
      rw [haE]
      have := readSlots_lt _ i hi
      show i + (1 + Expr.arity eD) < 1 + Expr.arity eD + Expr.arity (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
        (Expr.tensor (readCap 𝐥𝐨 (letterCapOf 𝐥𝐨 (𝐡𝐝)) (portWordAt (𝐰𝐬 r₀) qp))
          (leafIdent (𝐔).signature (Rw.map 𝐥𝐨))))
      omega
    refine plusColourCoords_false_of_kind_on X t hpl hold haw ?_
    rw [hdisc.2 _ hlt, hkE]
    change (Expr.kindIdx (Expr.comp eD _)).getD _ 0 = _
    rw [kindIdx_comp_right]
    exact hka
  refine ⟨u, eD, pD, hD, hE, hfree, ?_⟩
  refine (congrArg (fun x : Σ u v, Expr (𝐔).signature u v =>
    (⟨x.1, x.2.1, dropReads (fun i => (𝐜𝐪 r₀) (i + d.o)) x.2.2⟩ : Σ u v, Expr (𝐔).signature u v)) hE).trans ?_
  exact congrArg (fun e => (⟨u, _, e⟩ : Σ u v, Expr (𝐔).signature u v))
    (closeTermE_dropReads (𝐔) 𝐥𝐨 (𝐡𝐝) _ _ _ eD (fun i => (𝐜𝐪 r₀) (i + d.o)) hfree)

set_option maxHeartbeats 4000000 in
/-- **The readers of the expanded pairing of a rotation at a key are off the colour turns** (Lemma 14.36, the colour
summands): at a key whose disc is the pairing `.pairing da Lw Y Rw pp` of the cap of the leaf ports of the listed
string `Yr`, `Y` of old letters, and whose disc stands in the closed expression, the expression of the key is the
expansion `eD` of `da` followed by the expanded pairing of the rotation of `Yr`; no reader slot of that pairing lies at
a colour turn; and with the readers at the colour turns replaced by identities, the expression of the key is that of
the pairing at `eD` with its readers at the shifted colour turns replaced. -/
theorem plusKey_rotate_colourFree_on
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record} {t : ClosedTextOn X (𝐰𝐬 r₀) c} {k : PlusDiscKey X}
    (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw Yr : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp)
    (hpp : pp.expr = (concreteCat X).capPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Yr))
    (hYr : (concreteCat X).Listed Yr) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    (d : PlusDiscAtDataOn X r₀ t) (hd : d.Valid hidt k) :
    ∃ (u : List (Fin (𝐔).letters))
      (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨))) (pD : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) ∧
        (⟨d.u, d.v, d.e⟩ : Σ u v, Expr (𝐔).signature u v) =
          ⟨u, _, rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD⟩ ∧
        (∀ i ∈ readSlots (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
            (Expr.tensor (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))),
          (𝐜𝐪 r₀) (i + (1 + Expr.arity eD) + d.o) = false) ∧
        (⟨d.u, d.v, dropReads (fun i => (𝐜𝐪 r₀) (i + d.o)) d.e⟩ : Σ u v, Expr (𝐔).signature u v) =
          ⟨u, _, rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr
            (dropReads (fun i => (𝐜𝐪 r₀) (i + 1 + d.o)) eD)⟩ := by
  have hcap : ∀ w, (plusX X (routeTyping X) (concExtra X)).cap w = some (readCap 𝐥𝐨 (letterCapOf 𝐥𝐨 (𝐡𝐝)) w) :=
    fun w => congrArg some (wordCapAt_noRail w)
  have he := hd.1
  change CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
    (flatten (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) = _ at he
  rw [hk] at hdk hv he
  obtain ⟨hvd, hfr, -, hsrc, -⟩ := hv
  have hL : (concreteCat X).Listed Lw := hdk.2 Lw (by simp [Disc.term, Term.idents])
  have hR : (concreteCat X).Listed Rw := hdk.2 Rw (by simp [Disc.term, Term.idents])
  have hpl : (concreteCat X).Listed (Y ++ dualStr (𝐊 r₀) Y) := by
    have := (hdk.1 pp (by simp [Disc.term, Term.parts])).2.1
    rw [show pp.src = Y ++ dualStr (𝐊 r₀) Y from hsrc] at this
    exact this
  have hdd : PartsDen (concreteCat X) r₀.program (da.term (𝐊 r₀)) := (partsDen_comp_iff.mp hdk).1
  change CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r₀.program)
      (.comp (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀)))
        (.tensor (flatten (concreteCat X) r₀.program (.ident Lw))
          (.tensor pp.expr (flatten (concreteCat X) r₀.program (.ident Rw))))) = _ at he
  rw [hpp] at he
  obtain ⟨u, eD, pD, hD, hE⟩ := expandVars_rotatePairing (concreteCat X) r₀.program (𝐡𝐝) hcap _ Lw Yr Rw hL hYr hR he
  obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h hdd hvd
  have hx := congrArg (fun x : (Σ u v, Expr (𝐔).signature u v) × List ℕ => x.1.2.1) (Option.some.inj (h₀.symm.trans hD))
  simp only [hfr, List.map_append, List.append_assoc] at hx
  have hmid : (Y ++ dualStr (𝐊 r₀) Y).map 𝐥𝐨 = rotWord (𝐔) 𝐥𝐨 Yr := by
    have h1 := List.append_cancel_left hx
    simp only [← List.append_assoc] at h1
    have h2 := List.append_cancel_right h1
    rw [List.map_append]
    exact h2
  have hdisc := DiscAt.kindIdx_getD hd.2
  have hkE := congrArg (fun x : Σ u v, Expr (𝐔).signature u v => Expr.kindIdx x.2.2) hE
  have haE := congrArg (fun x : Σ u v, Expr (𝐔).signature u v => Expr.arity x.2.2) hE
  simp only at hkE haE
  have hfree : ∀ i ∈ readSlots (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
      (Expr.tensor (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (leafIdent (𝐔).signature (Rw.map 𝐥𝐨)))),
      (𝐜𝐪 r₀) (i + (1 + Expr.arity eD) + d.o) = false := by
    intro i hi
    obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨a, ha, hka⟩ := kindIdx_of_readSlots_getElem? _ hk0
    have haw : a ∈ (Y ++ dualStr (𝐊 r₀) Y).map 𝐥𝐨 := by
      rw [hmid]
      exact readLetters_rotTail (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr a (List.mem_of_getElem? ha)
    have hlt : i + (1 + Expr.arity eD) < Expr.arity d.e := by
      rw [haE]
      have := readSlots_lt _ i hi
      show i + (1 + Expr.arity eD) < 1 + Expr.arity eD + Expr.arity (Expr.tensor (leafIdent (𝐔).signature (Lw.map 𝐥𝐨))
        (Expr.tensor (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (leafIdent (𝐔).signature (Rw.map 𝐥𝐨))))
      omega
    refine plusColourCoords_false_of_kind_on X t hpl hold haw ?_
    rw [hdisc.2 _ hlt, hkE]
    change (Expr.kindIdx (Expr.comp eD _)).getD _ 0 = _
    rw [kindIdx_comp_right]
    exact hka
  refine ⟨u, eD, pD, hD, hE, hfree, ?_⟩
  refine (congrArg (fun x : Σ u v, Expr (𝐔).signature u v =>
    (⟨x.1, x.2.1, dropReads (fun i => (𝐜𝐪 r₀) (i + d.o)) x.2.2⟩ : Σ u v, Expr (𝐔).signature u v)) hE).trans ?_
  exact congrArg (fun e => (⟨u, _, e⟩ : Σ u v, Expr (𝐔).signature u v))
    (rotTermE_dropReads (𝐔) 𝐥𝐨 (𝐡𝐝) _ _ _ eD (fun i => (𝐜𝐪 r₀) (i + d.o)) hfree)


variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))


set_option maxHeartbeats 4000000 in
/-- **The value of the key of a pairing of a closing with the colour summands summed, in the form of Rule 3** (Lemma
14.36 with Lemma 14.52): at a key whose disc is the pairing `.pairing da Lw Y Rw pp` of the cap of the port `qp`, `Y` of
old letters, with the data of a disc at its position, the term of `da` expands to `eD`, and at every labelling `ℓ` of
the text the value of the disc of the key with the colour summands summed is the station row of the pairing at `eD`
with its readers at the shifted colour turns replaced, at labels `μ` heterogeneously equal to the labels of the key,
and at the numbers of the front; Rule 3 holds there (`plusClose_rule3_any`). -/
theorem plusKeyDiscSumOn_close_val
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record} {t : ClosedTextOn X (𝐰𝐬 r₀) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))} {qp : ℕ × Bool}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hpp : pp.expr = .cap qp) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) :
    ∃ (u : List (Fin (𝐔).letters))
      (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (𝐰𝐬 r₀) qp) ++
        portWordAt (𝐰𝐬 r₀) qp).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))) (pD : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) ∧
        ∀ ℓ : PlusTextLabOn t,
          ∃ (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨)
              (portWordAt (𝐰𝐬 r₀) qp) (dropReads (fun i => (𝐜𝐪 r₀) (i + 1 + hex.choose.o)) eD))))
            (hvw : hex.choose.v = Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨)),
            HEq ((𝐔).labelsToMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e)
              (dropLab (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e (plusDiscLabKOn X hex.choose ℓ))) μ ∧
            (plusKeyDiscSumOn X hid frZ dfl (plusColourCqOn X) r₀ t k (words := words)).val ℓ =
              stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
                ((𝐔).toMirrors (closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨)
                  (portWordAt (𝐰𝐬 r₀) qp) (dropReads (fun i => (𝐜𝐪 r₀) (i + 1 + hex.choose.o)) eD)))
                μ (frontOfNums hex.choose.v (plusFrontKOn X frZ r₀ t k ℓ))
                ((frontOfNums_letters _ _).trans hvw) k.2.2.2 := by
  obtain ⟨u, eD, pD, hD, -, -, hdrop⟩ :=
    plusKey_close_colourFree_on X (hid r₀ t) h hdk hv hk hpp hold hex.choose hex.choose_spec
  refine ⟨u, eD, pD, hD, fun ℓ => ?_⟩
  obtain ⟨μ, hvw, hμ, hrow⟩ := plus_stationRow_sigma X hdrop
    ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e (plusDiscLabKOn X hex.choose ℓ)))
  refine ⟨μ, hvw, hμ, ?_⟩
  rw [plusKeyDiscSumOn_val X hid frZ dfl (plusColourCqOn X) r₀ t k hex ℓ]
  exact hrow _ _ _ _

set_option maxHeartbeats 4000000 in
/-- **The value of the key of a pairing of a rotation with the colour summands summed, in the form of Rule 3**
(Lemma 14.36 with Lemma 14.52): as `plusKeyDiscSumOn_close_val`, at the pairing of the cap of the leaf ports of the listed
string `Yr`; Rule 3 holds there (`plusRotate_rule3_any`). -/
theorem plusKeyDiscSumOn_rotate_val
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record} {t : ClosedTextOn X (𝐰𝐬 r₀) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw Yr : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp)
    (hpp : pp.expr = (concreteCat X).capPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Yr))
    (hYr : (concreteCat X).Listed Yr) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) :
    ∃ (u : List (Fin (𝐔).letters))
      (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨))) (pD : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) ∧
        ∀ ℓ : PlusTextLabOn t,
          ∃ (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr
              (dropReads (fun i => (𝐜𝐪 r₀) (i + 1 + hex.choose.o)) eD))))
            (hvw : hex.choose.v = Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨)),
            HEq ((𝐔).labelsToMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e)
              (dropLab (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e (plusDiscLabKOn X hex.choose ℓ))) μ ∧
            (plusKeyDiscSumOn X hid frZ dfl (plusColourCqOn X) r₀ t k (words := words)).val ℓ =
              stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
                ((𝐔).toMirrors (rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr
                  (dropReads (fun i => (𝐜𝐪 r₀) (i + 1 + hex.choose.o)) eD)))
                μ (frontOfNums hex.choose.v (plusFrontKOn X frZ r₀ t k ℓ))
                ((frontOfNums_letters _ _).trans hvw) k.2.2.2 := by
  obtain ⟨u, eD, pD, hD, -, -, hdrop⟩ :=
    plusKey_rotate_colourFree_on X (hid r₀ t) h hdk hv hk hpp hYr hold hex.choose hex.choose_spec
  refine ⟨u, eD, pD, hD, fun ℓ => ?_⟩
  obtain ⟨μ, hvw, hμ, hrow⟩ := plus_stationRow_sigma X hdrop
    ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e (plusDiscLabKOn X hex.choose ℓ)))
  refine ⟨μ, hvw, hμ, ?_⟩
  rw [plusKeyDiscSumOn_val X hid frZ dfl (plusColourCqOn X) r₀ t k hex ℓ]
  exact hrow _ _ _ _

end SymPlGH.Paper.Section14Record
