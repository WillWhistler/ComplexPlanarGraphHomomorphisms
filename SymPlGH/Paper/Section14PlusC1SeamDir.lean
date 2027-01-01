module

public import SymPlGH.Paper.Section14PlusC1SeamSide
public import SymPlGH.Paper.Section14PlusC1SeamRange

/-!
# The directions of the values of the keys of the list at the root with seams at an outcome (Lemma 14.56, in the proof
of Lemma 14.36)

At an outcome of the run, the disc of every key of the list at the root with seams has a port of at most
`plusPortBound + 1` letters and a front of old letters, which are lines at every lift; so the value of the key at the
closed text of the data of the root has its direction among the directions `plusDir (plusPortBound + 1)` of the
expansion (`plusGateVal_seam_dir_run`: the premise `hrange` of `PlusC1StepPremises`, from the values alone).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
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
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐥𝐨" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The pieces of the discs of the keys. -/
local notation "𝐡𝐰" => arrHw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐥𝐰" => arrLw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐀𝐏" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))




/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The stations of the keys. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x

variable {words : List GroupWordNode}
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t)
  (ω₀ : 𝐎) (topOk : (x : Input D) → PlusTextLabels X (plusFoldText X H.concrete x) → Prop)

/-- The values of the keys with the root gate, read at the data of the root, at the list at the root with seams. -/
local notation "𝐕𝐬" => plusGateVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X)
  (plusRunStations' X H.concrete (plusSeamCands X)) ω₀
  (fun x k => plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X H.concrete x) k) topOk

set_option maxHeartbeats 8000000 in
/-- **The premise `hrange` of `PlusC1StepPremises` from the values at an outcome** (Lemma 14.56): at an input with an
outcome and the closed text `tT`, when the closed text of the data of the root is the expansion of the disc with seams of
the root and its bridge carries the tuples of `Inv` naming labels to tuples naming their relabelling, the value with
the root gate of every key of the list at the root with seams at every tuple of the domain of the fold has its
direction among the directions `plusDir (plusPortBound + 1)` of the expansion, hence among any directions `dir`
containing them. -/
theorem plusGateVal_seam_dir_run (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    {r' : ℕ} (dir : Fin r' → (𝐌).PRow) (hdir : Set.range (plusDir X Cf finite (plusPortBound X + 1)) ⊆ Set.range dir)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r.program)
      (flatten (concreteCat X) r.program
        ((plusRunDisc' X H.concrete (plusSeamCands X) x).term (plusKinds (concreteCat X) r.program))) =
        some (⟨[], [], (rd x r tT).tD.E⟩, (rd x r tT).tD.ps))
    (hrel : ∀ (zT : PlusTextTuple X r tT) (ℓ : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT →
      plusLab (runWs X Cp r) tT.hE zT = some ℓ →
        plusLab (runWs X Cp r) (rd x r tT).tD.hE ((rd x r tT).B.tuple zT) = some ((rd x r tT).relabel ℓ))
    {t : ℕ} (ht : t < (𝐋' x).length) :
    ∀ z, plusFoldDom X H.concrete words x z → lineDir (routeLetters X).K.K (𝐕𝐬 x t z) ∈ Set.range dir := by
  intro z hz
  rw [plusGateVal_seam X H.concrete frZ dfl rd ω₀ topOk hT ht z]
  have hd := (plusFoldDom_seam X H.concrete words hT z).mp hz
  obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r) tT.hE words hd
  rw [hℓ]
  have hz' := hrel _ _ hd hℓ
  have hm := plusListKey_mem_seam X H.concrete x ht
  have hex : ∃ d : PlusDiscAtDataOn X r (rd x r tT).tD, d.Valid (plusHidOn X r (rd x r tT).tD) (𝐋' x)[t] :=
    plusKeyValid_seam X H.concrete (t := (rd x r tT).tD) hR (plusHidOn X r (rd x r tT).tD) hm (𝐋' x)[t].2.2
  obtain ⟨hP, hv, hpd, hold⟩ := plusSeamListKey_facts X H h (k := (𝐋' x)[t]) (List.getElem_mem ht)
  have hfront := plusKeyFront_old X hex hP hv hpd hold
  have hu := (plusKey_port_front_on X rfl (plusHidOn X r (rd x r tT).tD) hP hpd hv hex.choose hex.choose_spec).1
  have hport : (𝐋' x)[t].1.port.length ≤ plusPortBound X + 1 :=
    discEntryPort_le' H (plusRunLeaf X) h (plusRunDisc'_at_run X H h) _ hm
  refine hdir ?_
  change lineDir (routeLetters X).K.K ((plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r
    (rd x r tT).tD (𝐋' x)[t] (words := words)).val ((rd x r tT).relabel ℓ)) ∈ _
  rw [plusKeyDiscSumOn_val_of X (plusHidOn X) frZ dfl (plusColourCoordsOn X) hex hz']
  refine plusDir_spec X Cf finite (plusPortBound X + 1) (𝐋' x)[t].2.2.1 _ _ ?_ _ _ ?_ (𝐋' x)[t].2.2.2
  · rw [hu, List.length_map]
    exact hport
  · exact selWord_isLine _ _ fun a ha l => plusLifted_isLine_old X (routeTyping X) (concExtra X) l a
      (hfront a (by rwa [frontOfNums_letters] at ha))

end SymPlGH.Paper.Section14Record
