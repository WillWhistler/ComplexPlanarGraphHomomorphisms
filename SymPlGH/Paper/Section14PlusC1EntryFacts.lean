module

public import SymPlGH.Paper.Section14PlusC1SeamSide
public import SymPlGH.Paper.Section14PlusKeyTopAt
public import SymPlGH.Paper.Section14PlusKeyInnerValsOn
public import SymPlGH.Paper.Section14PlusKeyFactsOn

/-!
# The front numbers, the lifts and the top labels of the keys of the list at the root with seams (proof of Lemma 14.36)

The front numbers of the keys read at the coordinates of their fronts in the disc with seams of the root of the record
(`plusSeamFrZ`, with `plusSeamFrZ_numsAt` the premise `hfr` and `plusSeamFrZ_at_root` the form at the disc of
the root); the lift of a key of the list at the root with seams is
the right lift of its disc (`plusSeamListKey_lift`, Lemma 13.17); the top label of the disc of a key does not depend on
its station (`plusKeyDiscSumOn_top_station`); the top label of a key at a tuple of the closed text of an input
(`plusTextTop_aux`, `plusKeyTopAt_seam`).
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

/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The lifted datum with its matrices, as in the keys. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

/-! ## The front numbers of the keys -/

/-- **The front numbers of the keys at the disc with seams of the root**: at a closed text of a record, the front
numbers of a key at the coordinates of its front in the pruned family of the disc with seams of the root of the
record (`plusSeamRootDisc`), the names of the runs those of the closed text (`plusHidOn`). -/
def plusSeamFrZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a) :=
  fun r₀ {_ _} t k => plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t)
    (plusKeyFrontVars X r₀ t.E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r₀) k.2.1)

/-- **The front numbers `plusSeamFrZ` read at the coordinates of the positions** (the premise `hfr`). -/
theorem plusSeamFrZ_numsAt (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (k : PlusDiscKey X) (z : t.Tuple) :
    plusSeamFrZ X (Cp := Cp) r₀ t k z =
      numsAt (fun i a => plusPresNum ws t.hE (plusHidOn X r₀ t) z i a)
        (plusKeyFrontVars X r₀ t.E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r₀) k.2.1) := rfl

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x

/-! ## The lift of a key of the list -/

set_option maxHeartbeats 4000000 in
/-- **The lift of a key of the list at the root with seams is the right lift of its disc** (Lemma 13.17, Lemma 14.43):
at a closed text whose closed expression is the expansion of the disc with seams of the root, the lift of every key of
the list is the right lift `leftLift σ W 1` of every disc standing at its position. -/
theorem plusSeamListKey_lift {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r.program) c}
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r.program)
      (flatten (concreteCat X) r.program
        ((plusRunDisc' X H.concrete (plusSeamCands X) x).term (plusKinds (concreteCat X) r.program))) =
        some (⟨[], [], t.E⟩, t.ps))
    (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {k : PlusDiscKey X} (hk : k ∈ 𝐋' x) :
    ∀ d : PlusDiscAtDataOn X r t, d.Valid hidt k → k.2.2.1 = leftLift (𝐓𝐋𝐔).σ d.W 1 := by
  have hΔ' := plusRunDisc'_at_run X H h
  obtain ⟨hP, hv, -, hpd, -⟩ := plusRootDisc'_facts X H h hΔ'
  have hst : plusRunStepLift' X H.concrete (plusSeamCands X) x =
      plusRootStepLift X r ((plusRunDisc' X H.concrete (plusSeamCands X) x).term (𝐊 r)) := by
    unfold plusRunStepLift'
    rw [h]
  have hmem : k ∈ plusDiscList (plusRunDisc' X H.concrete (plusSeamCands X) x) (plusRunLeaf X)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r
        ((plusRunDisc' X H.concrete (plusSeamCands X) x).term (𝐊 r)))) := by
    have hk' := hk
    unfold plusRunList' plusRunStations' at hk'
    rwa [hst] at hk'
  have hsub := (Disc.family_sub (𝐊 r) _ hv _ (mem_family_of_mem_plusDiscList hmem)).1
  exact plusKey_lift_eq_on X rfl hidt hP hR hpd (Disc.term_typed (𝐊 r) _ hv).1 hsub
    (plusKey_reached_offset X _ hmem).2


set_option maxHeartbeats 4000000 in
/-- **The front numbers `plusSeamFrZ` at the disc with seams of the root of an outcome**: at an outcome, with `Δ'` the
disc with seams at the root, they are the front numbers at the coordinates of the fronts in the pruned family of
`Δ'`. -/
theorem plusSeamFrZ_at_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ' : Disc Letter 𝐀𝐏}
    (hΔ' : Record.discAt' (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (plusSeamCands X) (recordKit X Cp.tagPeriod) r root = some Δ')
    {ws : WordProgram} {c : CExpr (𝐔).signature} (tc : ClosedTextOn X ws c) (k' : PlusDiscKey X) (z : tc.Tuple) :
    plusSeamFrZ X (Cp := Cp) r tc k' z =
      plusFrontVarNumsOn X r tc (plusHidOn X r tc) (plusKeyFrontVars X r tc.E (plusRunLeaf X) Δ' k'.2.1) z := by
  have e2 := plusRunDisc'_at_run X H h
  rw [hΔ'] at e2
  have e3 : Δ' = plusSeamRootDisc X (Cp := Cp) r := (Option.some.inj e2).trans (plusSeamRootDisc_eq X H h).symm
  subst e3
  rfl

/-! ## The top labels of the keys -/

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
  (cq : (r₀ : Record) → {ws : WordProgram} →
      {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} → ClosedTextOn X ws c → ℕ → Bool)

set_option maxHeartbeats 4000000 in
/-- **The top label of the disc of a key does not depend on its station**: at two keys with the same disc, position and
lift, standing in the closed text, the top labels at the labels a tuple names agree. -/
theorem plusKeyDiscSumOn_top_station {ws : WordProgram} {c : CExpr (𝐔).signature} {r₀ : Record}
    {t : ClosedTextOn X ws c} (δ : Disc Letter 𝐀𝐏) (p : List Step) (ρ : Equiv.Perm 𝐕) (c₁ c₂ : Fin (𝐌).blocks)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (δ, p, (ρ, c₁))) {z : t.Tuple} {ℓ : PlusTextLabOn t}
    (hz : plusLab ws t.hE z = some ℓ) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₁)) (words := words)).top ℓ =
      (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (δ, p, (ρ, c₂)) (words := words)).top ℓ := by
  have hex₂ : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (δ, p, (ρ, c₂)) := hex
  rw [plusKeyDiscSumOn_top_of X hid frZ dfl cq hex hz, plusKeyDiscSumOn_top_of X hid frZ dfl cq hex₂ hz]
  rfl

/-- **The top label of a key at a tuple of the closed text of an input**, read through the names of the tuple. -/
theorem plusTextTop_aux {κ : Type}
    (G : (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → 𝐏)
    (k : κ) : ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) {r : Record} {tT : PlusClosedText X Cp r}
      (hT : o = some ⟨r, tT⟩) (z : Fin (plusTextArity X o) → Fin 𝐝) (n : Option (PlusTextLabels X o)),
      plusTextNames X o z = n →
      (match n with
        | some ℓ => plusTextPermOf X G o k ℓ
        | none => 1) =
      (plusLab (runWs X Cp r) tT.hE (cast (congrArg (fun o => Fin (plusTextArity X o) → Fin 𝐝) hT) z)).elim 1
        (G r tT k)
  | _, r, tT, rfl, z, n, h => by
      subst h
      simp only [plusTextNames, plusTextPermOf, cast_eq]
      cases plusLab (runWs X Cp r) tT.hE z <;> rfl


set_option maxHeartbeats 4000000 in
/-- **The top label of a key at a tuple of an input with a closed text**: the top label of its disc read at the data of
the root at the relabelled labels the tuple names, `1` where it names none. -/
theorem plusKeyTopAt_seam (S : Section14Concrete X Cp)
    (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t) {x : Input D} {r : Record}
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X S x = some ⟨r, tT⟩) (k : PlusDiscKey X)
    (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    plusKeyTopAt X frZ dfl S rd x k z (words := words) =
      (plusLab (runWs X Cp r) tT.hE (cast (congrArg (fun o => Fin (plusTextArity X o) → Fin 𝐝) hT) z)).elim 1
        (fun ℓ => plusRootTopOn X frZ dfl r (rd x r tT).tD k ((rd x r tT).relabel ℓ) (words := words)) := by
  have h := plusTextTop_aux X (fun r t k ℓ => plusRootTopOn X frZ dfl r (rd x r t).tD k ((rd x r t).relabel ℓ)
    (words := words)) k (plusFoldText X S x) hT z (plusFoldNames X S x z) rfl
  revert h
  unfold plusKeyTopAt
  rcases plusFoldNames X S x z with _ | ℓ <;> exact id

end SymPlGH.Paper.Section14Record
