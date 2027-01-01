module

public import SymPlGH.Paper.Section14PlusC3BendValOn
public import SymPlGH.Paper.Section14PlusC3FrontOn
public import SymPlGH.Paper.Section14PlusC3PairLines
public import SymPlGH.Paper.Section14PlusC3PairCons
public import SymPlGH.Paper.Section14PlusRootSuppColourOn

/-!
# The value of the key of a bend at the closed text of the disc of the root (Lemma 14.52, proof of Lemma 14.36)

At the closed text of the flattened term of the disc `Δ` of the fold, at the names of the runs, the premises of
`plusKeyDiscSum_bend_on` are discharged: the labels of a key are consistent at its lift on `Inv`
(`plusKey_colour_drop_consistent_on`), the letters of its front are lines (`plusKey_front_lines_on`), and its front is
read at its front variables. So where the values of the labelling of the root at the front variables of a key of a bend
are those at the readers of its cups, and the two readers of every letter of the cups carry the same value (the paired
parts lie on the same runs), the value of the key is a nonzero multiple of the unit row of the empty port
(`plusKeyDiscSum_bend_root_on`).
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

/-- The program of the expansion of a record. -/
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
/-- The readout marker of the pairings. -/
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
/-- The kit of loops of the expansion. -/
local notation "𝐊𝐋" => plusLoopCaps X (routeTyping X) (concExtra X)

/-- Numbers read at coordinates are read at coordinates with the same values. -/
theorem tselReadAt_congr_vals {n : ℕ} {readers : Fin n → ℕ} {vals : ℕ → ℕ} {tw : TSel readers} {fv cv : List ℕ}
    (h : TSelReadAt vals tw fv) (hl : fv.length = cv.length)
    (he : ∀ i < fv.length, vals (fv.getD i 0) = vals (cv.getD i 0)) : TSelReadAt vals tw cv := by
  unfold TSelReadAt at h ⊢
  rw [h]
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  simp only [List.length_map] at h1
  have := he i h1
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by omega)] at this
  simpa using this

set_option maxHeartbeats 4000000 in
/-- **The labels of the disc of a key of the list of the fold, with the colour readers replaced, are consistent at the
lift of the station of the key** (Lemma 14.43, Lemma 14.52), on `Inv` of a closed text whose expression is the expansion
of the term of a valid disc `Δ` whose parts denote values. -/
theorem plusKey_colour_drop_consistent_on {r₀ : Record} {c : CExpr (𝐔).signature} {t : ClosedTextOn X (𝐰𝐬 r₀) c}
    {k : PlusDiscKey X} (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid hidt k)
    {words : List GroupWordNode} {z : t.Tuple}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀) t.hE words z) (cq : ℕ → Bool) :
    (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) k.2.2.1
      ((𝐔).toMirrors (dropReads (fun i => cq (i + hex.choose.o)) hex.choose.e))
      ((𝐔).labelsToMirrors _ (dropLab (fun i => cq (i + hex.choose.o)) hex.choose.e (hex.choose.lab z))) := by
  obtain ⟨hsub, -⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_plusDiscList hmem)
  have hρ := plusKey_lift_eq_on X rfl hidt h hR hd (Disc.term_typed (𝐊 r₀) Δ hv).1 hsub
    (plusKey_reached_offset X _ hmem).2 hex.choose hex.choose_spec
  rw [hρ]
  exact plusDiscAt_drop_consistent (hE := t.hE) hidt hz hex.choose_spec.2 _

set_option maxHeartbeats 4000000 in
/-- **The letters of the front of the expansion at a key with a front of old letters are lines at every lift**, at a
closed text. -/
theorem plusKey_front_lines_on {r₀ : Record} {c : CExpr (𝐔).signature} {t : ClosedTextOn X (𝐰𝐬 r₀) c}
    {k : PlusDiscKey X} (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀)) (hf : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (d : PlusDiscAtDataOn X r₀ t) (hd : d.Valid hidt k) :
    ∀ a ∈ d.v, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l a) := by
  have hvd := (plusKey_port_front_on X rfl hidt h hdk hv d hd).2
  intro a ha l
  rw [hvd] at ha
  exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l a
    (plus_front_numbered X (routeTyping X) (concExtra X) (concreteCat X) (fun m hm => hm) hf a ha)

variable {words : List GroupWordNode}
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a bend at the closed text of the disc of the root** (Lemma 14.52, Rule 3 of the fold of
Lemma 14.36): at the closed text of the flattened term of a valid disc `Δ` with empty front, its parts denoting values,
its pairings closings or rotations and safe for the readout marker, at the names of the runs, with the front numbers
of every key read at its front variables, a key of the list of the fold whose disc is the bend `.bend Xw` has, at the
labels of a tuple of `Inv`, as its value `κ` times the unit row of the empty port at its block, with `κ ≠ 0`, when the
values of the labelling of the root at the front variables of the key are those at the coordinates of the readers of
the nested read cups of the bend (`cupChainCoords`), and the values at the two readers of every letter of the cups agree
(Lemma 14.52: the paired parts lie on the same runs). -/
theorem plusKeyDiscSum_bend_root_on (r₀ : Record)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (t : ClosedTextOn X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hvΔ : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hsafe : Δ.SafePairs (𝐊 r₀) (fun a : Letter => a.1 ∈ (concreteCat X).oldNames))
    (hfr : ∀ k' z, frZ r₀ t k' z =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k'.2.1) z)
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    {Xw : Word} (hk : k.1 = .bend Xw) (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusHidOn X r₀ t) k)
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (𝐰𝐬 r₀) t.hE z = some ℓ)
    (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀) t.hE words z)
    (hA : ∀ i < 2 * Xw.length,
      valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (plusHidOn X r₀ t) z) ((plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k.2.1).getD i 0) =
        valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (plusHidOn X r₀ t) z)
          (((cupChainCoords (𝐊𝐋) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + hex.choose.o)).getD i 0))
    (hB : ∀ i < Xw.length,
      valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (plusHidOn X r₀ t) z)
          (((cupChainCoords (𝐊𝐋) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + hex.choose.o)).getD i 0) =
        valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (plusHidOn X r₀ t) z)
          (((cupChainCoords (𝐊𝐋) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + hex.choose.o)).getD
            (2 * Xw.length - 1 - i) 0)) :
    ∃ κ : (routeLetters X).K.K, κ ≠ 0 ∧
      (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r₀ t k (words := words)).val ℓ =
        κ • (𝐌𝐋).mrow (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim []) ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim [])
          (routeLetters X).K.K) [] rfl k.2.2.2 := by
  have hmem := mem_plusDiscList.mp hkl
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ (mem_family_of_mem_plusDiscList hkl)
  have hdk := partsDen_at_sub hdΔ hsub
  have hfk : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r₀) _ (fun _ h => h) hvΔ hsafe (by rw [hfront]; simp) hkl
  have hold : ∀ a ∈ Xw, a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    refine hfk a ?_
    rw [hk]
    exact List.mem_append_left _ ha
  have hcons := plusKey_colour_drop_consistent_on X (plusHidOn X r₀ t) h hvΔ hdΔ t.hE hkl hex hinv
    (plusColourCqOn X r₀ t)
  have hline := plusKey_front_lines_on X (plusHidOn X r₀ t) h hdk hvk hfk hex.choose hex.choose_spec
  obtain ⟨κ, hval, hne⟩ := plusKeyDiscSum_bend_on X (plusHidOn X) frZ dfl hex hdk hk hold hz hcons hline
  refine ⟨κ, ?_, hval⟩
  -- the front is read at the coordinates of the readers of the cups
  have hR0 := plusKey_frontVarNumsOn_readAt_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp t.hE hkl (plusHidOn X r₀ t) hex z
  rw [← hfr] at hR0
  have hflen : (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k.2.1).length = 2 * Xw.length := by
    rw [plusKeyFrontVars_length_keys_on X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp t.hE hkl, hk]
    simp [Disc.front, dualStr]
    omega
  have hclen : ((cupChainCoords (𝐊𝐋) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + hex.choose.o)).length =
      2 * Xw.length := by
    rw [List.length_map]
    refine (length_cupChainCoords _ _).trans ((length_bendWord _ _).trans ?_)
    simp
  have hcc := tselReadAt_congr_vals hR0 (by rw [hflen, hclen]) (fun i hi => hA i (by omega))
  refine hne hcc ?_
  refine legsAgree_of_readAt_mirror (𝐊𝐋) (𝐡𝐫) k.2.2.1 _ _ k.2.2.2 _ _ _ hcc (by rw [hclen, List.length_map]) ?_
  intro i hi
  rw [List.length_map] at hi ⊢
  exact hB i hi

end SymPlGH.Paper.Section14Record
