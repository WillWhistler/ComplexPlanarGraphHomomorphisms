module

public import SymPlGH.Paper.Section14PlusC1ArrCanonSeam
public import SymPlGH.Paper.Section14PlusWrapOldNames

/-!
# The permutation of the front of the disc inside a wrap, as a program (proof of Lemma 14.36)

At a letter of a band the lift reads the front word of the disc inside the wrap only through its permutation
(`PlusWrapRawR.Matches`). The machine of `arrTopPC`, which carries the permutation of the front of every disc, run from
right to left over the tokens of the disc number `t` of the family without its first token, leaves on top the disc
inside the wrap with the permutation of its front: the tokens of the string of the wrap leave the stack unchanged
(`wrapFront_fold`). So one program prints the permutation of the front of the disc inside every wrap of the family
(`wrapFrontPermP_run`), and at the root with seams one program of the input and the row prints the permutation of the
front of the disc inside the wrap of the row (`wrapFrontPerm_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (WInfo wIsB windowsOf PB RB oWB BB NB)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run natProgram natProgram_run)

section Generic

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {H : Type} [Group H] [Fintype H] [DecidableEq H] (σ : Fin n → H)
  {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (lo : Letter → Fin n)

/-- **The machine over the string of a wrap and the tokens of the disc inside it** leaves on top the disc inside the
wrap with the permutation of its front, whatever tokens follow. -/
theorem wrapFront_fold {d : SDisc P} {d' : Disc Letter (Section14Composite.Piece P)} (h : DRel Cat ws d d')
    (chi : STerm P) (rest : List (DTok P)) :
    (((Term.stoks chi ++ (Disc.stoks Cat ws d ++ rest)).map (arrFTokC (N := 0) σ Cat ws lo)).reverse.foldl
      (arrStepC n 0 0 H σ) []).getD 0 (arrDfltC n 0 0 H) = arrDiscValC σ Cat ws lo d' := by
  rw [List.map_append, List.reverse_append, List.foldl_append, List.map_append, List.reverse_append,
    List.foldl_append, arrFoldC_disc σ Cat ws lo d d' h, arrFoldC_term]
  rfl

variable (letterP : Program Letter ℕ PB natBitEncoding)
  (permP : Bool → Program (WordProgram × List SItem) H (prodBitEncoding programBits (listBitEncoding PB))
    (finTypeBits H))
  {I : Type} {eI : BitEncoding I} (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (tP : Program I ℕ eI NB)
  (wins : Program I (List WInfo) eI wIsB) (wsP : Program I WordProgram eI programBits)

variable (n) in
/-- **The permutation of the front of the disc inside the wrap number `t` of the family**, as a program: the
permutation of the front of the top letter of the machine over the tokens from the disc number `t` on, without the
first. -/
def wrapFrontPermP : Program I H eI (finTypeBits H) :=
  (ofFiniteDomain (stkBits (α := ArrValC n 0 0 H)) (finTypeBits H) ArrValC.front).comp
    (arrTopPC n 0 0 σ letterP permP (dropP (natProgram 1) (ndsP toksP tP)) wins wsP)

/-- **The program prints the permutation of the front of the disc inside the wrap number `t` of the family of a
disc**, from the tokens of a symbolic disc that spells it. -/
theorem wrapFrontPermP_run (hlo : ∀ a, letterP.run a = (lo a).val)
    (hperm : ∀ d ws' s, (permP d).run (ws', s) =
      wordPerm σ ((if d then WordNode.dualWord (s.flatMap (portWordAt ws')) else s.flatMap (portWordAt ws')).map lo))
    (x : I) (hw : wins.run x = windowsOf 0 (Cat.plusProgram ws)) (hws : wsP.run x = Cat.plusProgram ws)
    {Δs : SDisc P} {Δ : Disc Letter (Section14Composite.Piece P)}
    (h : DRel Cat ws Δs Δ) (ht : toksP.run x = Disc.stoks Cat ws Δs) {t : ℕ} (htt : tP.run x = t)
    {p Xs : Word} {chi : Term Letter (Section14Composite.Piece P)} {da : Disc Letter (Section14Composite.Piece P)}
    {pos : List Step} (hfam : Δ.family[t]? = some (.wrap p Xs chi da, pos)) :
    (wrapFrontPermP n σ letterP permP toksP tP wins wsP).run x =
      wordPerm σ ((Disc.front (plusKinds Cat ws) da).map lo) := by
  have hrel := discPrunedFamily_rel (fun _ : SDisc P => false)
    (fun _ : Disc Letter (Section14Composite.Piece P) => false) (fun _ _ _ => rfl) Δs Δ h
  rw [discPrunedFamily_nopr, discPrunedFamily_nopr] at hrel
  have hlen := hrel.length_eq
  have ht' : t < Δ.family.length := (List.getElem?_eq_some_iff.mp hfam).1
  have hts : t < Δs.family.length := by omega
  have hpair := List.forall₂_iff_get.mp hrel |>.2 t hts ht'
  have hget : Δ.family[t] = (.wrap p Xs chi da, pos) := (List.getElem?_eq_some_iff.mp hfam).2
  set es := Δs.family[t] with hes
  have hrel1 : DRel Cat ws es.1 (.wrap p Xs chi da) := by
    have := hpair.1; simp only [List.get_eq_getElem] at this; rw [hget] at this; exact this
  obtain ⟨ps, Ys, chis, ds, hes1⟩ : ∃ ps Ys chis ds, es.1 = .wrap ps Ys chis ds := by
    rcases hE : es.1 with ⟨ps, _ | ls, bs⟩ | ⟨ps, Ys, chis, ds⟩ | _ | _ | _ <;> rw [hE] at hrel1 <;>
      first | exact ⟨_, _, _, _, rfl⟩ | exact hrel1.elim
  rw [hes1] at hrel1
  have hfs : (Δs.family.map Prod.fst)[t]? = some (.wrap ps Ys chis ds) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hts]; exact congrArg some hes1
  obtain ⟨rest, hnds⟩ := nds_disc Cat ws Δs [] t _ hfs
  rw [List.append_nil] at hnds
  have htoks : (dropP (natProgram 1) (ndsP toksP tP)).run x = Term.stoks chis ++ (Disc.stoks Cat ws ds ++ rest) := by
    rw [dropP_run, natProgram_run, ndsP_run, ht, htt, hnds]
    simp [Disc.stoks]
  simp only [wrapFrontPermP, Program.comp_run, ofFiniteDomain_run]
  rw [arrTopPC_run σ Cat ws letterP permP _ wins wsP lo hlo hperm x hw hws, htoks,
    wrapFront_fold σ Cat ws lo hrel1.2.2.2 chis rest]
  rfl

end Generic

/-! ## The permutation of the front of the disc inside a wrap at the root with seams -/

section Instance

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH SymPlGH.Core
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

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

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod
local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐬𝐜" => plusSeamCands X
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
/-- The letters of the untyped datum. -/
local notation "𝐥𝐨" => plusLo X 𝐑 𝐞𝐱

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1280000 in
/-- **The permutation of the front of the disc inside the wrap of a row of the list at the root with seams, as a
program** of the input and the row (Lemma 14.36): at an outcome, at a row whose disc is a wrap `.wrap p Xs chi da`, the
lift `wordPerm σ V` of the front word `V` of `da` read in the letters of the untyped datum, at the kinds of any
record. -/
theorem wrapFrontPerm_exists :
    ∃ P : Program (Input D × ℕ) (Equiv.Perm (ClassVariant D DL DR C)) (prodBitEncoding (InputBits D) NB)
        (finTypeBits _),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ t (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length),
          ∀ (p Xs : Word) (chi : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏))
            (da : Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
            (plusRunList' X H.concrete 𝐬𝐜 x)[t].1 = .wrap p Xs chi da → ∀ r₀ : Record,
            P.run (x, t) = wordPerm (𝐓𝐋𝐔).σ ((da.front (plusKinds 𝐂 r₀.program)).map 𝐥𝐨) := by
  obtain ⟨toksP, htoks⟩ := discRootToksS_exists X H.concrete 𝐬𝐜 H.mapCosts
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  obtain ⟨jp, hj⟩ := plusFamilyRowPS_exists X H
  refine ⟨wrapFrontPermP (𝐏).R.letters (𝐓𝐋𝐔).σ (𝐂𝐏).letterOf
    (fun d => rOffPermP (𝐓𝐋𝐔) (𝐏).X (𝐂𝐏).letterOf (𝐂𝐏).letterOf_run d)
    (toksP.comp (projectFirst _ _)) jp
    ((windowsProgram 0).comp ((plusDiscWsP X H.concrete).comp (projectFirst _ _)))
    ((plusDiscWsP X H.concrete).comp (projectFirst _ _)), ?_⟩
  intro x r root h t ht p Xs chi da hb r₀
  obtain ⟨Δs, hΔs, hDR⟩ := sDiscAtS_of_discAt' X H.concrete 𝐬𝐜 h (plusRunDisc'_at_run X H h)
  have hfam := hj x r root h t ht
  rw [hb] at hfam
  rw [Disc.front_plusKinds 𝐂 r₀.program r.program]
  exact wrapFrontPermP_run (𝐓𝐋𝐔).σ 𝐂 r.program (𝐏).X.letterOf (𝐂𝐏).letterOf
    (fun d => rOffPermP (𝐓𝐋𝐔) (𝐏).X (𝐂𝐏).letterOf (𝐂𝐏).letterOf_run d)
    (toksP.comp (projectFirst _ _)) jp
    ((windowsProgram 0).comp ((plusDiscWsP X H.concrete).comp (projectFirst _ _)))
    ((plusDiscWsP X H.concrete).comp (projectFirst _ _))
    (𝐂𝐏).letterOf_run (fun d ws' s => rOffPermP_run (𝐓𝐋𝐔) (𝐏).X (𝐂𝐏).letterOf (𝐂𝐏).letterOf_run d ws' s) (x, t)
    (by rw [Program.comp_run, Program.comp_run, projectFirst_run, plusDiscWsP_run X H.concrete h, windowsProgram_run])
    (by rw [Program.comp_run, projectFirst_run, plusDiscWsP_run X H.concrete h])
    hDR (by rw [Program.comp_run, projectFirst_run]; exact htoks x r root h Δs hΔs) rfl hfam

end Instance

end SymPlGH.Paper.Section14Record
