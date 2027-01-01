module

public import SymPlGH.Paper.Section14PlusC3PairVal
public import SymPlGH.Paper.Section14PlusColourRule3KeyOn
public import SymPlGH.Paper.Section14PlusKeyInnerValsOn

/-!
# The value of the key of a pairing as a multiple of the value of the paired disc, at a closed text (Rule 3)

As `Section14PlusC3PairVal`, at a closed text `t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c` of any
compressed expression over the program of the record, the colour coordinates being those of `c` (`plusColourCqOn`):
`plusKeyDiscSum_close_pair_on`, `plusKeyDiscSum_rotate_pair_on` (Lemma 14.52, Rule 3 of the fold of Lemma 14.36).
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
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  (((concreteCat X).plusProgram r₀.program)) (c)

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

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a pairing of a closing is a multiple of the value of the key of the paired disc**
(Lemma 14.52, Rule 3 of the fold of Lemma 14.36): at a key whose disc is the pairing `.pairing da Lw Y Rw pp` of the cap
of the port `qp`, `Y` of old letters, and at the key of `da` at the position followed by `compL` and the same station,
with the colour summands summed, when the fronts of the two keys are read at the coordinates `fvp` of their positions,
the coordinates of the paired disc are those of the pairing with the coordinates of the readers of the cap inserted,
the labels of the key are consistent at its lift and the letters of the front of the paired disc are lines, the value of
the key is `c` times the value of the key of the paired disc; `c` does not vanish when the legs of the cap agree. -/
theorem plusKeyDiscSum_close_pair_on {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))} {qp : ℕ × Bool}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hpp : pp.expr = .cap qp) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    (hex' : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (da, k.2.1 ++ [Step.compL], k.2.2))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (((concreteCat X).plusProgram r₀.program)) t.hE z = some ℓ)
    (fvp : List Step → List ℕ)
    (hR : TSelReadAt (valsAt t.E (plusRootLab (((concreteCat X).plusProgram r₀.program)) t.hE (hid r₀ t) z))
      (frontOfNums hex.choose.v (frZ r₀ t k z)) (fvp k.2.1))
    (hR' : TSelReadAt (valsAt t.E (plusRootLab (((concreteCat X).plusProgram r₀.program)) t.hE (hid r₀ t) z))
      (frontOfNums hex'.choose.v (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)) (fvp (k.2.1 ++ [Step.compL])))
    (hlook : ∀ {u : List (Fin (𝐔).letters)}
      (eD : Expr (𝐔).signature u
          (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) ++
        portWordAt (((concreteCat X).plusProgram r₀.program)) qp).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))) (pD : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (((concreteCat X).plusProgram r₀.program))
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) →
        ∃ m, fvp (k.2.1 ++ [Step.compL]) = (pairFront (Lw.map 𝐥𝐨).length (fvp k.2.1)
          (closeCoords (𝐔) 𝐥𝐨 (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) eD
              hex.choose.o)).take m)
    (hcons : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) k.2.2.1
      ((𝐔).toMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e))
      ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e (hex.choose.lab z))))
    (hline : ∀ a ∈ hex'.choose.v, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a)) :
    ∃ c : (routeLetters X).K.K,
      (plusKeyDiscSumOn X hid frZ dfl (plusColourCqOn X) r₀ t k (words := words)).val ℓ =
        c • (plusKeyDiscSumOn X hid frZ dfl (plusColourCqOn X) r₀ t (da, k.2.1 ++ [Step.compL], k.2.2)
          (words := words)).val ℓ ∧
      (LegsAgree (plusLoopCaps X (routeTyping X) (concExtra X))
          (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)
              ((portWordAt (((concreteCat X).plusProgram r₀.program)) qp).map 𝐥𝐨).reverse
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
            (((frontOfNums hex'.choose.v (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)).drop
              (Lw.map 𝐥𝐨).length).take ((WordNode.dualWord (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) ++
                portWordAt (((concreteCat X).plusProgram r₀.program)) qp).map 𝐥𝐨).length)
            (leftLift (𝐓𝐋𝐔).σ ((WordNode.dualWord (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) ++
              portWordAt (((concreteCat X).plusProgram r₀.program)) qp).map 𝐥𝐨) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)))
          (((𝐌).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ((frontOfNums hex.choose.v (frZ r₀ t k z)).drop (Lw.map 𝐥𝐨).length)
            (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)) k.2.2.2).getD k.2.2.2) → c ≠ 0) := by
  obtain ⟨u, eD, pD, hD, hE, hfree, -⟩ :=
    plusKey_close_colourFree_on X (hid r₀ t) h hdk hv hk hpp hold hex.choose hex.choose_spec
  obtain ⟨m, hm⟩ := hlook eD pD hD
  rw [plusKeyDiscSumOn_val_of X hid frZ dfl (plusColourCqOn X) hex hz,
    plusKeyDiscSumOn_val_of X hid frZ dfl (plusColourCqOn X) hex' hz]
  have hsp := hex.choose_spec
  have hsp' := hex'.choose_spec
  generalize hex.choose = d at *
  generalize hex'.choose = d' at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  obtain ⟨du', dv', de', dps', dW', dob', dlab'⟩ := d'
  have h1 := congrArg Sigma.fst hE
  simp only at h1
  subst h1
  obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.mp hE
  have h2' := eq_of_heq h2
  have h3 := congrArg Sigma.fst h2'
  simp only at h3
  subst h3
  obtain ⟨-, h4⟩ := Sigma.mk.inj_iff.mp h2'
  have h4' := eq_of_heq h4
  subst h4'
  -- the paired disc stands at the position followed by `compL`
  have hsub : subAt
      (closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) eD)
          dlab
      [Step.compL] = some ⟨_, _, eD, fun z => (dlab z).2.1⟩ :=
    subAt_nil (Z := t.Tuple) eD (fun z => (dlab z).2.1)
  have hin := DiscAt.of_subAt (𝐓𝐋𝐔).σ [Step.compL] _ dlab (leftLift (𝐓𝐋𝐔).σ dW 1) eD _ hsub
  have htr := DiscAt.trans hin hsp.2
  obtain ⟨hs, -, ho, -⟩ := DiscAt.unique htr hsp'.2
  have g1 := congrArg Sigma.fst hs
  simp only at g1
  subst g1
  obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp hs
  have g2' := eq_of_heq g2
  have g3 := congrArg Sigma.fst g2'
  simp only at g3
  subst g3
  obtain ⟨-, g4⟩ := Sigma.mk.inj_iff.mp g2'
  have g4' := eq_of_heq g4
  have g5 := congrArg Sigma.fst g4'
  simp only at g5
  subst g5
  obtain ⟨-, g6⟩ := Sigma.mk.inj_iff.mp g4'
  have g6' := eq_of_heq g6
  subst g6'
  subst ho
  -- the numbers of the front of the paired disc
  set tw := frontOfNums (Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨)) (frZ r₀ t k z) with htwdef
  have hw : tw.letters = Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨) := frontOfNums_letters _ _
  have hcapR := closeTermE_reads_at (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨)
      (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) eD (dlab z) (hsp.2.labShift z)
  have hout : TSelReadAt (valsAt t.E (plusRootLab (((concreteCat X).plusProgram r₀.program)) t.hE (hid r₀ t) z))
      ((tselTake tw hw).1 ++ (tselDrop tw hw).1) (fvp k.2.1) := by
    rw [tselTake_append]; exact hR
  have hin' := pairFront_readAt hout hcapR
  have hlen : (tselTake tw hw).1.length = (Lw.map 𝐥𝐨).length := by
    have := congrArg List.length (tselTake tw hw).2
    simpa [TSel.letters] using this
  rw [hlen] at hin'
  have hlk : fvp (k.2.1 ++ [Step.compL]) = pairFront (Lw.map 𝐥𝐨).length (fvp k.2.1)
      (closeCoords (𝐔) 𝐥𝐨 (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) eD dob)
          := by
    dsimp only at hm
    rw [hm]
    apply List.take_of_length_le
    have e1 := TSelReadAt.length_eq hR'
    have e2 := TSelReadAt.length_eq hin'
    rw [hm, List.length_take] at e1
    rw [frontOfNums_length] at e1
    have e3 := congrArg List.length (tselTake tw hw).2
    have e4 := congrArg List.length (tselDrop tw hw).2
    have e5 := congrArg List.length (letters_tselOfReads (R := 𝐓𝐃) (S := (𝐔).signature) (readers := 𝐫𝐝) _
      (dlab z).2.2.2.2.2.1.2.1)
    simp only [TSel.letters, List.length_map, List.length_append, List.nil_append] at e1 e2 e3 e4 e5 ⊢
    omega
  rw [← hlk] at hin'
  have htw' : frontOfNums
      (Lw.map 𝐥𝐨 ++
          ((WordNode.dualWord (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) ++
              (portWordAt (((concreteCat X).plusProgram r₀.program)) qp)).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))
      (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z) =
      (tselTake tw hw).1 ++ (tselOfReads _ (dlab z).2.2.2.2.2.1.2.1 ++ (tselDrop tw hw).1) := by
    refine tsel_eq_of_readAt ?_ hR' hin'
    rw [frontOfNums_letters, tsel_letters_append₃, (tselTake tw hw).2, letters_tselOfReads, (tselDrop tw hw).2]
    rfl
  obtain ⟨e1, e2⟩ := plus_close_pair_rows X Lw Rw (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) eD
      (fun i => (𝐜𝐪 r₀) (i + dob)) hfree (dlab z) k.2.2.1 k.2.2.2
    tw hw _ (frontOfNums_letters _ _) htw' hcons hline
  refine ⟨_, e1.trans ?_, fun hL => e2 ?_⟩
  · congr 1
    refine plus_stationRow_dropQ X eD (dlab z).2.1 (funext fun i => ?_) _ _ _ _
    show (𝐜𝐪 r₀) (i + 1 + dob) = (𝐜𝐪 r₀) (i + ((pathWO eD []).2 + 1 + dob))
    rw [pathWO_nil_at]
    congr 1
    omega
  · have hd : (tselDrop tw hw).1 = tw.drop (Lw.map 𝐥𝐨).length := rfl
    have hc : tselOfReads _ (dlab z).2.2.2.2.2.1.2.1 =
        (((frontOfNums
            (Lw.map 𝐥𝐨 ++
                ((WordNode.dualWord (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) ++
                    (portWordAt (((concreteCat X).plusProgram r₀.program)) qp)).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))
          (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)).drop (Lw.map 𝐥𝐨).length).take
            ((WordNode.dualWord (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) ++
                (portWordAt (((concreteCat X).plusProgram r₀.program)) qp)).map 𝐥𝐨).length) := by
      rw [htw', ← hlen, List.drop_left]
      have hl2 : (tselOfReads _ (dlab z).2.2.2.2.2.1.2.1).length =
          ((WordNode.dualWord (portWordAt (((concreteCat X).plusProgram r₀.program)) qp) ++
              (portWordAt (((concreteCat X).plusProgram r₀.program)) qp)).map 𝐥𝐨).length := by
        have := congrArg List.length (letters_tselOfReads (R := 𝐓𝐃) _ (dlab z).2.2.2.2.2.1.2.1)
        simpa [TSel.letters] using this
      rw [← hl2, List.take_left]
    rw [hd, hc]
    exact hL

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a pairing of a rotation is a multiple of the value of the key of the paired disc**
(Lemma 14.52, Rule 3 of the fold of Lemma 14.36): at a key whose disc is the pairing `.pairing da Lw Y Rw pp` of the cap
of the leaf ports of the listed string `Yr`, `Y` of old letters, and at the key of `da` at the position followed by
`compL` and the same station,
with the colour summands summed, when the fronts of the two keys are read at the coordinates `fvp` of their positions,
the coordinates of the paired disc are those of the pairing with the coordinates of the readers of the cap inserted,
the labels of the key are consistent at its lift and the letters of the front of the paired disc are lines, the value of
the key is `c` times the value of the key of the paired disc; `c` does not vanish when the legs of the cap agree. -/
theorem plusKeyDiscSum_rotate_pair_on {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw Yr : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp)
    (hpp : pp.expr = (concreteCat X).capPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Yr))
    (hYr : (concreteCat X).Listed Yr) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames)
    (hex' : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (da, k.2.1 ++ [Step.compL], k.2.2))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (((concreteCat X).plusProgram r₀.program)) t.hE z = some ℓ)
    (fvp : List Step → List ℕ)
    (hR : TSelReadAt (valsAt t.E (plusRootLab (((concreteCat X).plusProgram r₀.program)) t.hE (hid r₀ t) z))
      (frontOfNums hex.choose.v (frZ r₀ t k z)) (fvp k.2.1))
    (hR' : TSelReadAt (valsAt t.E (plusRootLab (((concreteCat X).plusProgram r₀.program)) t.hE (hid r₀ t) z))
      (frontOfNums hex'.choose.v (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)) (fvp (k.2.1 ++ [Step.compL])))
    (hlook : ∀ {u : List (Fin (𝐔).letters)}
      (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨))) (pD : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (((concreteCat X).plusProgram r₀.program))
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) →
        ∃ m, fvp (k.2.1 ++ [Step.compL]) = (pairFront (Lw.map 𝐥𝐨).length (fvp k.2.1)
          (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD hex.choose.o)).take m)
    (hcons : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) k.2.2.1
      ((𝐔).toMirrors (dropReads (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e))
      ((𝐔).labelsToMirrors _ (dropLab (fun i => (𝐜𝐪 r₀) (i + hex.choose.o)) hex.choose.e (hex.choose.lab z))))
    (hline : ∀ a ∈ hex'.choose.v, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a)) :
    ∃ c : (routeLetters X).K.K,
      (plusKeyDiscSumOn X hid frZ dfl (plusColourCqOn X) r₀ t k (words := words)).val ℓ =
        c • (plusKeyDiscSumOn X hid frZ dfl (plusColourCqOn X) r₀ t (da, k.2.1 ++ [Step.compL], k.2.2)
          (words := words)).val ℓ ∧
      (LegsAgree (plusLoopCaps X (routeTyping X) (concExtra X))
          (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1) (Yr.map 𝐥𝐨).reverse
          ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
            (((frontOfNums hex'.choose.v (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)).drop
              (Lw.map 𝐥𝐨).length).take (rotWord (𝐔) 𝐥𝐨 Yr).length)
            (leftLift (𝐓𝐋𝐔).σ (rotWord (𝐔) 𝐥𝐨 Yr) (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)))
          (((𝐌).leftOf ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ((frontOfNums hex.choose.v (frZ r₀ t k z)).drop (Lw.map 𝐥𝐨).length)
            (leftLift (𝐓𝐋𝐔).σ (Rw.map 𝐥𝐨) k.2.2.1)) k.2.2.2).getD k.2.2.2) → c ≠ 0) := by
  obtain ⟨u, eD, pD, hD, hE, hfree, -⟩ :=
    plusKey_rotate_colourFree_on X (hid r₀ t) h hdk hv hk hpp hYr hold hex.choose hex.choose_spec
  obtain ⟨m, hm⟩ := hlook eD pD hD
  rw [plusKeyDiscSumOn_val_of X hid frZ dfl (plusColourCqOn X) hex hz,
    plusKeyDiscSumOn_val_of X hid frZ dfl (plusColourCqOn X) hex' hz]
  have hsp := hex.choose_spec
  have hsp' := hex'.choose_spec
  generalize hex.choose = d at *
  generalize hex'.choose = d' at *
  obtain ⟨du, dv, de, dps, dW, dob, dlab⟩ := d
  obtain ⟨du', dv', de', dps', dW', dob', dlab'⟩ := d'
  have h1 := congrArg Sigma.fst hE
  simp only at h1
  subst h1
  obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.mp hE
  have h2' := eq_of_heq h2
  have h3 := congrArg Sigma.fst h2'
  simp only at h3
  subst h3
  obtain ⟨-, h4⟩ := Sigma.mk.inj_iff.mp h2'
  have h4' := eq_of_heq h4
  subst h4'
  have hsub : subAt (rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD) dlab
      [Step.compL] = some ⟨_, _, eD, fun z => (dlab z).2.1⟩ :=
    subAt_nil (Z := t.Tuple) eD (fun z => (dlab z).2.1)
  have hin := DiscAt.of_subAt (𝐓𝐋𝐔).σ [Step.compL] _ dlab (leftLift (𝐓𝐋𝐔).σ dW 1) eD _ hsub
  have htr := DiscAt.trans hin hsp.2
  obtain ⟨hs, -, ho, -⟩ := DiscAt.unique htr hsp'.2
  have g1 := congrArg Sigma.fst hs
  simp only at g1
  subst g1
  obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp hs
  have g2' := eq_of_heq g2
  have g3 := congrArg Sigma.fst g2'
  simp only at g3
  subst g3
  obtain ⟨-, g4⟩ := Sigma.mk.inj_iff.mp g2'
  have g4' := eq_of_heq g4
  have g5 := congrArg Sigma.fst g4'
  simp only at g5
  subst g5
  obtain ⟨-, g6⟩ := Sigma.mk.inj_iff.mp g4'
  have g6' := eq_of_heq g6
  subst g6'
  subst ho
  set tw := frontOfNums (Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨)) (frZ r₀ t k z) with htwdef
  have hw : tw.letters = Lw.map 𝐥𝐨 ++ ([] ++ Rw.map 𝐥𝐨) := frontOfNums_letters _ _
  have hcapR := rotTermE_reads_at (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD (dlab z) (hsp.2.labShift z)
  have hout : TSelReadAt (valsAt t.E (plusRootLab (((concreteCat X).plusProgram r₀.program)) t.hE (hid r₀ t) z))
      ((tselTake tw hw).1 ++ (tselDrop tw hw).1) (fvp k.2.1) := by
    rw [tselTake_append]; exact hR
  have hin' := pairFront_readAt hout hcapR
  have hlen : (tselTake tw hw).1.length = (Lw.map 𝐥𝐨).length := by
    have := congrArg List.length (tselTake tw hw).2
    simpa [TSel.letters] using this
  rw [hlen] at hin'
  have hlk : fvp (k.2.1 ++ [Step.compL]) = pairFront (Lw.map 𝐥𝐨).length (fvp k.2.1)
      (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) Yr eD dob) := by
    dsimp only at hm
    rw [hm]
    apply List.take_of_length_le
    have e1 := TSelReadAt.length_eq hR'
    have e2 := TSelReadAt.length_eq hin'
    rw [hm, List.length_take] at e1
    rw [frontOfNums_length] at e1
    have e3 := congrArg List.length (tselTake tw hw).2
    have e4 := congrArg List.length (tselDrop tw hw).2
    have e5 := TSelReadAt.length_eq hcapR
    have e6 : (rotWord (𝐔) 𝐥𝐨 Yr).length = 2 * Yr.length := by
      rw [rotWord_eq]; simp [WordNode.dualWord]; omega
    simp only [rotTermCoords, List.length_map] at e5
    have e7 := e5.trans (length_rotCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Yr)
    clear e5
    simp only [TSel.letters, List.length_map, List.length_append, List.nil_append, e6] at e1 e2 e3 e4 ⊢
    omega
  rw [← hlk] at hin'
  obtain ⟨e1, e2, htw'⟩ := plus_rotate_pair_rows X Lw Rw Yr eD (fun i => (𝐜𝐪 r₀) (i + dob)) hfree (dlab z)
    k.2.2.1 k.2.2.2 tw hw _ (frontOfNums_letters _ _) _ _ hR' hin' hcons hline
  refine ⟨_, e1.trans ?_, fun hL => e2 ?_⟩
  · congr 1
    refine plus_stationRow_dropQ X eD (dlab z).2.1 (funext fun i => ?_) _ _ _ _
    show (𝐜𝐪 r₀) (i + 1 + dob) = (𝐜𝐪 r₀) (i + ((pathWO eD []).2 + 1 + dob))
    rw [pathWO_nil_at]
    congr 1
    omega
  · have hd : (tselDrop tw hw).1 = tw.drop (Lw.map 𝐥𝐨).length := rfl
    have hl2 : (rotTselM (R := 𝐓𝐃) (readers := 𝐫𝐝) (𝐔) 𝐥𝐨 (𝐡𝐝) Yr
        ((𝐔).labelsToMirrors _ (dlab z).2.2.2.2.2.1)).length = (rotWord (𝐔) 𝐥𝐨 Yr).length := by
      have h3 := congrArg List.length (frontOfNums_letters (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨))
        (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z))
      rw [htw'] at h3
      have h4 := congrArg List.length (tselDrop tw hw).2
      have hl' := hlen
      simp only [TSel.letters, List.map_append, List.length_append, List.length_map, List.nil_append] at h3 h4 hl'
      omega
    have hc : rotTselM (R := 𝐓𝐃) (readers := 𝐫𝐝) (𝐔) 𝐥𝐨 (𝐡𝐝) Yr ((𝐔).labelsToMirrors _ (dlab z).2.2.2.2.2.1) =
        (((frontOfNums (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rw.map 𝐥𝐨))
          (frZ r₀ t (da, k.2.1 ++ [Step.compL], k.2.2) z)).drop (Lw.map 𝐥𝐨).length).take
            (rotWord (𝐔) 𝐥𝐨 Yr).length) := by
      rw [htw', ← hlen, List.drop_left, ← hl2, List.take_left]
    rw [hd, hc]
    exact hL

end SymPlGH.Paper.Section14Record
