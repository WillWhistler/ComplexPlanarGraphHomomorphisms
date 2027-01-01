module

public import SymPlGH.Paper.Section14PlusKeyOnT
public import SymPlGH.Paper.Section14PlusKeyComm
public import SymPlGH.Paper.Section14PlusC1EntryFacts
public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeysOn
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamPorts

/-!
# Geometry of the keys of an outcome on the original layout

The station, port, letters and selection are determined by the expression
and its front readers, independently of the block identity on the labels.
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
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x

variable {words : List GroupWordNode}
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) → PlusDiscKey X →
    t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

attribute [local instance] Classical.propDecidable

local notation "𝐰" => runWs X Cp r
local notation "𝐊" => plusKinds (concreteCat X) r.program
local notation "𝚫" => plusRunDisc' X H.concrete (plusSeamCands X) x


section Key

variable {r : Record} {t : PlusClosedText X Cp r}

set_option maxHeartbeats 2600000 in
/-- Reading at the front ensures selection for every label on the original text. -/
theorem plusKeyOnT_geom (ρ : PlusRootRead X r t) (k : PlusDiscKey X) (d : PlusDiscAtDataOn X r ρ.tD)
    (N : ℕ)
    (hreach : (𝐓𝐋𝐔).Reached (𝐌) k.2.2.1 k.2.2.2)
    (hport : d.u.length ≤ N)
    (hlines : ∀ tw : TSel (𝐫𝐝), tw.letters = d.v →
      ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1), (𝐌).isLine y.1) :
    PlusKeyGeom (plusKeyOnT X dfl ρ (plusKeyDiscZOfOn X frZ dfl r ρ.tD k d)) N := by
  refine ⟨hreach, hport, hlines, ?_, ?_⟩
  · intro z ℓ hz
    have hc : plusCodes 𝐰 t.toOn.hE z = ℓ := by unfold plusCodes; rw [hz]; rfl
    exact ⟨congrArg (fun y => (plusKeyDiscZOfOn X frZ dfl r ρ.tD k d).labK (ρ.relabel y)) hc,
      congrArg (fun y => (plusKeyDiscZOfOn X frZ dfl r ρ.tD k d).frontK (ρ.relabel y)) hc⟩
  · intro z _
    let ℓ := ρ.relabel (plusCodes 𝐰 t.hE z)
    let f := plusFrontKOn X frZ r ρ.tD k ℓ
    have hg := unitL_mapSig_readsLabN (T := 𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (hreaders := 𝐡𝐫) (mat' := 𝐦𝐌) (𝐔).embedIdx
      (𝐔).input_embedIdx (𝐔).output_embedIdx (plusTwist_lawsAct X (routeTyping X) (concExtra X))
      (plusTwistsLetters X (routeTyping X) (concExtra X)) k.2.2.1 d.v f
    change SelectedIn (𝐥𝐰) ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ d.u k.2.2.1) k.2.2.1
        ((𝐔).toMirrors (frontReadE d.e)) ((𝐔).labelsToMirrors (frontReadE d.e)
          (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 d.e (plusDiscLabKOn X d ℓ) f)) 1 1)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (frontOfNums d.v f) (leftLift (𝐓𝐋𝐔).σ d.v k.2.2.1))
    rw [plusKeyDisc_labelsToMirrors X (fun _ => f) k d.e]
    exact frontRead_selectedInG (plusTwist_lawsAct X (routeTyping X) (concExtra X)) _ k.2.2.1 _ _ _ _ _ hg _
      (fun _ _ => rfl)


end Key

set_option maxHeartbeats 3500000 in
/-- The geometry for every key at an outcome. -/
theorem plusKeySumOnT_geom_run {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : PlusClosedText X Cp r}
    (ρ : PlusRootRead X r t)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r.program)
      (flatten (concreteCat X) r.program ((𝚫).term (𝐊))) = some (⟨[], [], ρ.tD.E⟩, ρ.tD.ps))
    {k : PlusDiscKey X} (hk : k ∈ 𝐋' x) :
    PlusKeyGeom (plusKeySumOnT X frZ dfl ρ k) (plusPortBound X + 1) := by
  have hΔ := plusRunDisc'_at_run X H h
  obtain ⟨hP, -⟩ := plusRootDisc'_facts X H h hΔ
  have hst : plusRunStepLift' X H.concrete (plusSeamCands X) x =
      plusRootStepLift X r ((𝚫).term (𝐊)) := by
    unfold plusRunStepLift'
    rw [h]
  have hmem : k ∈ plusDiscList (𝚫) (plusRunLeaf X)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r ((𝚫).term (𝐊)))) := by
    have hk' := hk
    unfold plusRunList' plusRunStations' at hk'
    rwa [hst] at hk'
  have hm := (mem_plusDiscList.mp hmem).1
  have hex : ∃ d : PlusDiscAtDataOn X r ρ.tD, d.Valid (plusHidOn X r ρ.tD) k :=
    plusKeyValid_seam X H.concrete (t := ρ.tD) hR (plusHidOn X r ρ.tD) hm k.2.2
  obtain ⟨-, hkv, hkpd, hold⟩ := plusSeamListKey_facts X H h hk
  have hport : k.1.port.length ≤ plusPortBound X + 1 := discEntryPort_le' H (plusRunLeaf X) h hΔ _ hm
  unfold plusKeySumOnT
  rw [plusKeyDiscSumOn_eq X (plusHidOn X) frZ dfl (plusColourCoordsOn X) hex]
  refine plusKeyOnT_geom X frZ dfl ρ k _ _ (plusKey_reached_offset X _ hmem).1
    (plusKey_port_le_on X rfl (plusHidOn X r ρ.tD) hP hkpd hkv hport hex.choose hex.choose_spec) ?_
  intro tw htw y hy
  obtain ⟨l, a, ha, hya⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ _ y hy
  rw [htw] at ha
  rw [hya]
  exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l a (plusKeyFront_old X hex hP hkv hkpd hold a ha)

set_option maxHeartbeats 3500000 in
/-- Kinds of the actual front coordinates used by the seam layout. -/
theorem plusKeySumOnT_front_run {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : PlusClosedText X Cp r}
    (ρ : PlusRootRead X r t)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r.program)
      (flatten (concreteCat X) r.program ((𝚫).term (𝐊))) = some (⟨[], [], ρ.tD.E⟩, ρ.tD.ps))
    {k : PlusDiscKey X} (hk : k ∈ 𝐋' x)
    (d : PlusDiscAtDataOn X r ρ.tD) (hd : d.Valid (plusHidOn X r ρ.tD) k) :
    PlusFrontVarsKindsOn X r ρ.tD k.2.2.1 d.v
      (plusKeyFrontVars X r ρ.tD.E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) k.2.1) := by
  have hΔ := plusRunDisc'_at_run X H h
  obtain ⟨hP, hv, hf, hpd, hpair, -⟩ := plusRootDisc'_facts X H h hΔ
  have hst : plusRunStepLift' X H.concrete (plusSeamCands X) x =
      plusRootStepLift X r ((𝚫).term (𝐊)) := by
    unfold plusRunStepLift'
    rw [h]
  have hmem : k ∈ plusDiscList (𝚫) (plusRunLeaf X)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r ((𝚫).term (𝐊)))) := by
    have hk' := hk
    unfold plusRunList' plusRunStations' at hk'
    rwa [hst] at hk'
  obtain ⟨-, hkv, hkpd, -⟩ := plusSeamListKey_facts X H h hk
  rw [(plusKey_port_front_on X rfl (plusHidOn X r ρ.tD) hP hkpd hkv d hd).2, plusSeamRootDisc_eq X H h]
  exact plusFrontVarsKindsOn_keys X r ρ.tD rfl hP (plusRunLeaf X) hv hf hpd hpair hR hmem


end SymPlGH.Paper.Section14Record
