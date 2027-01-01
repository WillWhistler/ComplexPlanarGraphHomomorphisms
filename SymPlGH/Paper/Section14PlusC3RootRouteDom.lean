module

public import SymPlGH.Paper.Section14PlusC3PairAllOn

/-!
# The values of the keys of bends and pairings at the closed text of the disc of the root, on the route domain

The consistency of the labelling of the root at a tuple of a closed text (and so at every disc of its list) uses of
`Inv` only the route domain of the codes of the tuple (`PlusRouteDomAt`): the codes decode at the kinds of the
variables, and at the occurrences of natural lifts they are the code of `1` (Lemma 14.35, the permitted lists at
natural coupons are the unit). So the values of the keys of bends and of pairings at the closed text of the disc of the
root (Lemma 14.52, Rule 3 of the fold of Lemma 14.36) hold at every tuple naming the labels whose codes lie in the route
domain (`plusKeyDiscSum_bend_root_rd`, `plusKeyDiscSum_close_pair_root_rd`, `plusKeyDiscSum_rotate_pair_root_rd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section14Composite

section RouteDomGeneric

private theorem empty_wordCoords_rd {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (X : CompressedExpansion S)
    (c : CExpr S) : wordCoords ws X (fun _ => []) c = [] := by
  induction c <;> simp_all [wordCoords]

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}

local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex 𝐟 𝐜 (routePerm X) l a
local notation "𝐔" => plusRD X R ex
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐦𝐌" => routeMatM (plusCore X R ex) 𝐟 𝐜

set_option maxHeartbeats 3000000 in

/-- **The route domain of the codes of a tuple** of a closed text: the codes decode at the kinds of the variables,
and at the occurrences of natural lifts they are the code of `1`. -/
def PlusRouteDomAt (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
    {ps : List ℕ} (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (z : 𝒵) : Prop :=
  RouteDom (𝐫𝐝) (𝐜𝐨𝐝𝐞) (fun k ρ => (𝐓𝐃).LiftNatural (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
    ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) ρ k)
    (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) c (List.ofFn (plusCodes ws hE z))

set_option maxHeartbeats 3000000 in
/-- **The codes of a tuple of `Inv` lie in the route domain.** -/
theorem plusRouteDomAt_of_inv {words : List GroupWordNode} {z : 𝒵}
    (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) : PlusRouteDomAt ws hE z :=
  routeDom_of_textDomain (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
    (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (plusX X R ex) ws g hg) hE (plusML X R ex)
    (routeMat (plusCore X R ex) 𝐟 𝐜) (𝐫𝐝) (𝐡𝐫) (le_refl _) Finset.univ (plusTau X R ex) _ _ _ _ words
    (𝐜𝐨𝐝𝐞) (plusTwist_lawsAct X R ex) (plusTwistsLetters X R ex) (readerCount_le_textLabelCount 𝐓𝐃)
    hz (plusCodes_names hz)

set_option maxHeartbeats 3000000 in
/-- **The labelling of the root is consistent at a tuple whose codes lie in the route domain.** -/
theorem plusRootLab_consistent_of_routeDom (hid : 𝒵 → ℕ → Fin 𝐝) {z : 𝒵} (hdom : PlusRouteDomAt ws hE z) :
    (𝐓𝐃).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex))
      (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) 1 E (plusRootLab ws hE hid z) := by
  obtain ⟨ℓ, hc, hy, _⟩ := exists_consistent_agrees (𝐓𝐃) (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
    ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex)
    (plusAct X R ex) (𝐫𝐝) (plusRD_readerCount_pos X R ex) (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex)
    (plusX X R ex) ws (fun _ => []) (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
    (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (plusX X R ex) ws g hg)
    (fun _ _ _ _ _ i hi => False.elim (List.not_mem_nil hi)) (fun _ _ => List.nodup_nil) hE hdom
    (τ := []) (by erw [empty_wordCoords_rd ws (plusX X R ex) c]; exact .nil)
  exact plusRootLab_consistent_of (plusReaders_le X R ex) hid z ℓ hc hy

set_option maxHeartbeats 3000000 in
/-- **The induced labelling at any disc is consistent at a tuple whose codes lie in the route domain**, also after
summing colour readers. -/
theorem plusDiscAt_drop_consistent_routeDom (hid : 𝒵 → ℕ → Fin 𝐝) {z : 𝒵} (hz : PlusRouteDomAt ws hE z)
    {u v : List (Fin (𝐔).letters)} {e : Expr (𝐔).signature u v} {lab : 𝒵 → Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) e}
    {p : List Step} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ e lab 1 E (plusRootLab ws hE hid) p W o ρ) (Q : ℕ → Bool) :
    (𝐓𝐃).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex))
      (𝐦𝐌) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      ((𝐔).toMirrors (dropReads Q e)) ((𝐔).labelsToMirrors _ (dropLab Q e (lab z))) := by
  have hc := hD.liftConsistent (plusRootLab_consistent_of_routeDom hid hz)
  exact ((𝐓𝐋𝐔).cons_mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (mat := routeMat (plusCore X R ex) 𝐟 𝐜) (mat' := 𝐦𝐌) (𝐔).signatureMat_embedIdx (plusTwist X R ex)
    ρ _ _).mpr (liftConsistent_dropLab Q ρ e _ hc)

end RouteDomGeneric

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


set_option maxHeartbeats 4000000 in
/-- **The labels of the disc of a key of the list of the fold, with the colour readers replaced, are consistent at the
lift of the station of the key** (Lemma 14.43, Lemma 14.52), at a tuple of a closed text whose codes lie in the route domain, whose expression is the expansion
of the term of a valid disc `Δ` whose parts denote values. -/
theorem plusKey_colour_drop_consistent_rd {r₀ : Record} {c : CExpr (𝐔).signature} {t : ClosedTextOn X (𝐰𝐬 r₀) c}
    {k : PlusDiscKey X} (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid hidt k)
    {z : t.Tuple} (hz : PlusRouteDomAt (𝐰𝐬 r₀) t.hE z) (cq : ℕ → Bool) :
    (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) k.2.2.1
      ((𝐔).toMirrors (dropReads (fun i => cq (i + hex.choose.o)) hex.choose.e))
      ((𝐔).labelsToMirrors _ (dropLab (fun i => cq (i + hex.choose.o)) hex.choose.e (hex.choose.lab z))) := by
  obtain ⟨hsub, -⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_plusDiscList hmem)
  have hρ := plusKey_lift_eq_on X rfl hidt h hR hd (Disc.term_typed (𝐊 r₀) Δ hv).1 hsub
    (plusKey_reached_offset X _ hmem).2 hex.choose hex.choose_spec
  rw [hρ]
  exact plusDiscAt_drop_consistent_routeDom (hE := t.hE) hidt hz hex.choose_spec.2 _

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
labels of a tuple whose codes lie in the route domain, as its value `κ` times the unit row of the empty port at its block, with `κ ≠ 0`, when the
values of the labelling of the root at the front variables of the key are those at the coordinates of the readers of
the nested read cups of the bend (`cupChainCoords`), and the values at the two readers of every letter of the cups agree
(Lemma 14.52: the paired parts lie on the same runs). -/
theorem plusKeyDiscSum_bend_root_rd (r₀ : Record)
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
    (hinv : PlusRouteDomAt (𝐰𝐬 r₀) t.hE z)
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
  have hcons := plusKey_colour_drop_consistent_rd X (plusHidOn X r₀ t) h hvΔ hdΔ t.hE hkl hex hinv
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

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a pairing of a closing at the closed text of the disc of the root** (Lemma 14.52, Rule 3 of
the fold of Lemma 14.36): at the closed text of the flattened term of a valid disc `Δ` with empty front, its parts
denoting values, its pairings closings or rotations and safe for the readout marker, at the names of the runs, with the
front numbers of every key read at its front variables, with one start per run and the turn letters off the colour
turns linked to variables, a key of the list of the fold whose disc is a pairing of a closing not marked by the readout
marker has, at the labels of a tuple whose codes lie in the route domain, as its value a nonzero multiple of the value of the key of the paired
disc. -/
theorem plusKeyDiscSum_close_pair_root_rd (r₀ : Record)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (t : ClosedTextOn X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hvΔ : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hsafe : Δ.SafePairs (𝐊 r₀) (fun a : Letter => a.1 ∈ (concreteCat X).oldNames))
    (hfr : ∀ k' z, frZ r₀ t k' z =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k'.2.1) z)
    (hone : PlusOneStart X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))))
    (hP2 : ∀ x₁ m, (x₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
        (letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) 𝐥𝐨 (𝐡𝐝)) plusTabTurns
        (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) 0 0 →
      ¬ ColourTurnC (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X))) r₀.program
          (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) x₁ →
        VarLinked (P := plusDataAt X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) x₁)
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))} {qp : ℕ × Bool}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hl : 𝐋𝐟 (.pairing da Lw Y Rw pp) = false) (hpp : pp.expr = .cap qp)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusHidOn X r₀ t) k)
    (hex' : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusHidOn X r₀ t) (da, k.2.1 ++ [Step.compL], k.2.2))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (𝐰𝐬 r₀) t.hE z = some ℓ)
    (hinv : PlusRouteDomAt (𝐰𝐬 r₀) t.hE z) :
    ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
      (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r₀ t k (words := words)).val ℓ =
        c • (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r₀ t (da, k.2.1 ++ [Step.compL], k.2.2)
          (words := words)).val ℓ := by
  obtain ⟨k1, k2, k3⟩ := k
  simp only at hk hex hex' hkl hfr ⊢
  subst hk
  have hmem := mem_plusDiscList.mp hkl
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ (mem_family_of_mem_plusDiscList hkl)
  have hdk := partsDen_at_sub hdΔ hsub
  have hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames :=
    (readCapLeaf_pairing (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)).mp (by rw [hl]; simp)
  have hm' : (da, k2 ++ [Step.compL]) ∈ discPrunedFamily 𝐋𝐟 Δ :=
    discPrunedFamily_pairing_inner 𝐋𝐟 Δ hmem.1 hl
  have hkl' : (da, k2 ++ [Step.compL], k3) ∈
      plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))) := by
    rw [mem_plusDiscList, plusStations_compL X r₀ _ da (.pairing da Lw Y Rw pp) k2]
    exact ⟨hm', hmem.2⟩
  obtain ⟨hsub', hvk'⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ (mem_family_of_mem_discPruned 𝐋𝐟 Δ _ hm')
  have hdk' := partsDen_at_sub hdΔ hsub'
  have hfk : ∀ a ∈ (Disc.pairing da Lw Y Rw pp).front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r₀) _ (fun _ h => h) hvΔ hsafe (by rw [hfront]; simp) hkl
  have hfda := plusPair_inner_front_old X (k := (Disc.pairing da Lw Y Rw pp, k2, k3)) rfl hvk hfk hold
  have hR : TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (plusHidOn X r₀ t) z))
      (frontOfNums hex.choose.v (frZ r₀ t (Disc.pairing da Lw Y Rw pp, k2, k3) z))
      (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k2) := by
    rw [hfr]
    exact plusKey_frontVarNumsOn_readAt_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp t.hE hkl (plusHidOn X r₀ t) hex z
  have hR' : TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (plusHidOn X r₀ t) z))
      (frontOfNums hex'.choose.v (frZ r₀ t (da, k2 ++ [Step.compL], k3) z))
      (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ (k2 ++ [Step.compL])) := by
    rw [hfr]
    exact plusKey_frontVarNumsOn_readAt_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp t.hE hkl' (plusHidOn X r₀ t) hex' z
  have hlook : ∀ {u : List (Fin (𝐔).letters)}
      (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (𝐰𝐬 r₀) qp) ++
        portWordAt (𝐰𝐬 r₀) qp).map 𝐥𝐨 ++ Rw.map 𝐥𝐨))) (pD : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) →
        ∃ m, plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ (k2 ++ [Step.compL]) =
          (pairFront (Lw.map 𝐥𝐨).length (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k2)
            (closeCoords (𝐔) 𝐥𝐨 (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (𝐰𝐬 r₀) qp) eD hex.choose.o)).take m := by
    intro u eD pD hD
    obtain ⟨u₀, eD₀, pD₀, hD₀, hE₀, -, -⟩ :=
      plusKey_close_colourFree_on X (plusHidOn X r₀ t) h hdk hvk rfl hpp hold hex.choose hex.choose_spec
    have e := Option.some.inj (hD.symm.trans hD₀)
    have e1 := congrArg (fun x : (Σ u v, Expr (𝐔).signature u v) × List ℕ => x.1) e
    simp only at e1
    have g1 := congrArg Sigma.fst e1
    simp only at g1
    subst g1
    obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp e1
    have g2' := eq_of_heq g2
    obtain ⟨-, g3⟩ := Sigma.mk.inj_iff.mp g2'
    have g3' := eq_of_heq g3
    subst g3'
    exact plusKeyFrontVars_close_inner_on X r₀ t 𝐋𝐟 Δ hmem.1 rfl hl hpp hex.choose_spec eD hE₀
  have hcons := plusKey_colour_drop_consistent_rd X (plusHidOn X r₀ t) h hvΔ hdΔ t.hE hkl hex hinv
    (plusColourCqOn X r₀ t)
  have hline := plusKey_front_lines_on X (plusHidOn X r₀ t) (k := (da, k2 ++ [Step.compL], k3)) h hdk' hvk' hfda
    hex'.choose hex'.choose_spec
  obtain ⟨c, hval, hne⟩ := plusKeyDiscSum_close_pair_on X (plusHidOn X) frZ dfl hex h hdk hvk rfl hpp hold hex' hz
    (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ) hR hR' hlook hcons hline
  refine ⟨c, hne ?_, hval⟩
  exact plusClose_keyLegsAgree_on X hsub hex h hdk hvk rfl hpp hold hex' z _ _ (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ) hR hR'
    hlook hone hP2 (𝐊𝐋) _ _ _

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a pairing of a rotation at the closed text of the disc of the root** (Lemma 14.52, Rule 3 of
the fold of Lemma 14.36): at the closed text of the flattened term of a valid disc `Δ` with empty front, its parts
denoting values, its pairings closings or rotations and safe for the readout marker, at the names of the runs, with the
front numbers of every key read at its front variables, with one start per run and the turn letters off the colour
turns linked to variables, a key of the list of the fold whose disc is a pairing of a rotation not marked by the readout
marker has, at the labels of a tuple whose codes lie in the route domain, as its value a nonzero multiple of the value of the key of the paired
disc. -/
theorem plusKeyDiscSum_rotate_pair_root_rd (r₀ : Record)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (t : ClosedTextOn X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hvΔ : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hsafe : Δ.SafePairs (𝐊 r₀) (fun a : Letter => a.1 ∈ (concreteCat X).oldNames))
    (hfr : ∀ k' z, frZ r₀ t k' z =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k'.2.1) z)
    (hone : PlusOneStart X (𝐰𝐬 r₀) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))))
    (hP2 : ∀ x₁ m, (x₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
        (letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) 𝐥𝐨 (𝐡𝐝)) plusTabTurns
        (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) 0 0 →
      ¬ ColourTurnC (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X))) r₀.program
          (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) x₁ →
        VarLinked (P := plusDataAt X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) x₁)
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hl : 𝐋𝐟 (.pairing da Lw Y Rw pp) = false)
    (hnc : ∀ q, pp.expr ≠ CExpr.cap q)
    (hpp : pp.expr = (concreteCat X).capPorts r₀.program
      (Section14Composite.leafPorts (concreteCat X) r₀.program (WordNode.dualWord Y)))
    (hYr : (concreteCat X).Listed (WordNode.dualWord Y))
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusHidOn X r₀ t) k)
    (hex' : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusHidOn X r₀ t) (da, k.2.1 ++ [Step.compL], k.2.2))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (𝐰𝐬 r₀) t.hE z = some ℓ)
    (hinv : PlusRouteDomAt (𝐰𝐬 r₀) t.hE z) :
    ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
      (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r₀ t k (words := words)).val ℓ =
        c • (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCqOn X) r₀ t (da, k.2.1 ++ [Step.compL], k.2.2)
          (words := words)).val ℓ := by
  obtain ⟨k1, k2, k3⟩ := k
  simp only at hk hex hex' hkl hfr ⊢
  subst hk
  have hmem := mem_plusDiscList.mp hkl
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ (mem_family_of_mem_plusDiscList hkl)
  have hdk := partsDen_at_sub hdΔ hsub
  have hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames :=
    (readCapLeaf_pairing (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)).mp (by rw [hl]; simp)
  have hm' : (da, k2 ++ [Step.compL]) ∈ discPrunedFamily 𝐋𝐟 Δ :=
    discPrunedFamily_pairing_inner 𝐋𝐟 Δ hmem.1 hl
  have hkl' : (da, k2 ++ [Step.compL], k3) ∈
      plusDiscList Δ 𝐋𝐟 (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))) := by
    rw [mem_plusDiscList, plusStations_compL X r₀ _ da (.pairing da Lw Y Rw pp) k2]
    exact ⟨hm', hmem.2⟩
  obtain ⟨hsub', hvk'⟩ := Disc.family_sub (𝐊 r₀) Δ hvΔ _ (mem_family_of_mem_discPruned 𝐋𝐟 Δ _ hm')
  have hdk' := partsDen_at_sub hdΔ hsub'
  have hfk : ∀ a ∈ (Disc.pairing da Lw Y Rw pp).front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r₀) _ (fun _ h => h) hvΔ hsafe (by rw [hfront]; simp) hkl
  have hfda := plusPair_inner_front_old X (k := (Disc.pairing da Lw Y Rw pp, k2, k3)) rfl hvk hfk hold
  have hR : TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (plusHidOn X r₀ t) z))
      (frontOfNums hex.choose.v (frZ r₀ t (Disc.pairing da Lw Y Rw pp, k2, k3) z))
      (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k2) := by
    rw [hfr]
    exact plusKey_frontVarNumsOn_readAt_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp t.hE hkl (plusHidOn X r₀ t) hex z
  have hR' : TSelReadAt (valsAt t.E (plusRootLab (𝐰𝐬 r₀) t.hE (plusHidOn X r₀ t) z))
      (frontOfNums hex'.choose.v (frZ r₀ t (da, k2 ++ [Step.compL], k3) z))
      (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ (k2 ++ [Step.compL])) := by
    rw [hfr]
    exact plusKey_frontVarNumsOn_readAt_keys X r₀ t h 𝐋𝐟 hvΔ hfront hdΔ hp t.hE hkl' (plusHidOn X r₀ t) hex' z
  have hlook : ∀ {u : List (Fin (𝐔).letters)}
      (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 (WordNode.dualWord Y) ++ Rw.map 𝐥𝐨)))
      (pD : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐰𝐬 r₀)
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨u, _, eD⟩, pD) →
        ∃ m, plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ (k2 ++ [Step.compL]) =
          (pairFront (Lw.map 𝐥𝐨).length (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ k2)
            (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (WordNode.dualWord Y) eD hex.choose.o)).take m := by
    intro u eD pD hD
    obtain ⟨u₀, eD₀, pD₀, hD₀, hE₀, -, -⟩ :=
      plusKey_rotate_colourFree_on X (plusHidOn X r₀ t) h hdk hvk rfl hpp hYr hold hex.choose hex.choose_spec
    have e := Option.some.inj (hD.symm.trans hD₀)
    have e1 := congrArg (fun x : (Σ u v, Expr (𝐔).signature u v) × List ℕ => x.1) e
    simp only at e1
    have g1 := congrArg Sigma.fst e1
    simp only at g1
    subst g1
    obtain ⟨-, g2⟩ := Sigma.mk.inj_iff.mp e1
    have g2' := eq_of_heq g2
    obtain ⟨-, g3⟩ := Sigma.mk.inj_iff.mp g2'
    have g3' := eq_of_heq g3
    subst g3'
    exact plusKeyFrontVars_rotate_inner_on X r₀ t 𝐋𝐟 Δ hmem.1 rfl hl hnc hex.choose_spec eD hE₀
  have hcons := plusKey_colour_drop_consistent_rd X (plusHidOn X r₀ t) h hvΔ hdΔ t.hE hkl hex hinv
    (plusColourCqOn X r₀ t)
  have hline := plusKey_front_lines_on X (plusHidOn X r₀ t) (k := (da, k2 ++ [Step.compL], k3)) h hdk' hvk' hfda
    hex'.choose hex'.choose_spec
  obtain ⟨c, hval, hne⟩ := plusKeyDiscSum_rotate_pair_on X (plusHidOn X) frZ dfl hex h hdk hvk rfl hpp hYr hold hex' hz
    (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ) hR hR' hlook hcons hline
  refine ⟨c, hne ?_, hval⟩
  exact plusRotate_keyLegsAgree_on X hsub hex h hdk hvk rfl hpp hYr hold hex' z _ _ (plusKeyFrontVars X r₀ t.E 𝐋𝐟 Δ) hR hR'
    hlook hone hP2 (𝐊𝐋) _ _ _

end SymPlGH.Paper.Section14Record
