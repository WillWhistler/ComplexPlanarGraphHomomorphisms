module

public import SymPlGH.Paper.Section14PlusFacReadsKey
public import SymPlGH.Paper.Section14PlusKeyGateWire

/-!
# The readers of the read layers of the crossings of a crossing wrap read the right-end numbers (Lemma 14.36)

At a key whose disc is a crossing wrap `.wrap p Y χ da` by a string of old letters, with the readers of the colour
letters replaced, the readers of the read cups and read caps of the crossings `χ` read the numbers of the right ends
of the positions of `Y` in the order `crossReadsPat`: the letter `u` of `Y` runs from its cup into `χ` and into every
read cup and read cap there with no move (Lemma 14.42), so with one label per run the readers of its strand have the
name of its run at its right end (Lemma 14.47). This version uses only the route domain.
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
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.WalkTransport
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The discs of the keys. -/
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
    (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))



local notation "𝐂" => concreteCat X
local notation "𝐏𝐜" => colF (concreteCat X)

/-- The letters of a string of old letters and of its dual are kept. -/
private theorem plusCross_nc_word_rd {Y : Word} (hY : ∀ a ∈ Y, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) :
    (Y ++ WordNode.dualWord Y).all (fun a => !(𝐏𝐜) (𝐥𝐨 a)) = true := by
  rw [List.all_eq_true]
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · simp [plus_colF_old X (hY a h).1 (hold a h)]
  · simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at h
    obtain ⟨b, hb, rfl⟩ := h
    have := plus_colF_old X (hY b hb).2 (by simpa [dualLetter] using hold b hb)
    simpa [dualLetter] using this

attribute [local irreducible] routeKeyData plusCore plusTD

set_option maxHeartbeats 2800000 in
/-- **The readers of the read layers of the crossings of a crossing wrap read the right-end numbers** (Lemma 14.36,
Lemma 14.47): at a key whose disc is a crossing wrap `.wrap p (x :: Xs) χ da` by a string of old letters, in the
setting of `plusCrossCupReads_of_disc_rd`, with the readers at the colour turns replaced, the readers of the read cups
and read caps of `χ` read, in the order `crossReadsPat`, the numbers of the right ends of their positions. -/
theorem plusCrossChiReads_of_disc_rd {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : 𝔻} {leaf : 𝔻 → Bool} {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hpair : PlusPairings (concreteCat X) r₀.program Δ)
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hone : PlusOneStart X ws c) (hlink : PlusTurnsLinkedOn X r₀ ws c)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝔻} {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hXs : ∀ a ∈ x :: Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    (hold : ∀ a ∈ x :: Xs, a.1 ∈ (concreteCat X).oldNames)
    (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs))
    (hq : GateChiBound (concreteCat X) r₀.program chi)
    (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} →
      (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
    (hfr : ∀ z, frZ r₀ t k z =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) z)
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {wP wP' Cw up vd : List (Fin (𝐔).letters)} {eP : Expr (𝐔).signature wP wP'} {cupE : Expr (𝐔).signature [] Cw}
    {chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) (bandLeftW (𝐥𝐨) (x :: Xs) ++ up)}
    {ed : Expr (𝐔).signature up vd} {pd pχ : List ℕ}
    {h₁ : (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs) = wP' ++ Cw}
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
      (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁)}
    {W : List (Fin (𝐔).letters)} {o : ℕ}
    (hed : CExpr.expandVars (𝐗) ws (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd))
    (hχ : CExpr.expandVars (𝐗) ws (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ))
    (heP : CExpr.expandVars (𝐗) ws
      ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
        some (⟨wP, wP', eP⟩, []))
    (hC : CExpr.expandVars (𝐗) ws ((concreteCat X).cupPorts r₀.program
      (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs))) = some (⟨_, _, cupE⟩, []))
    (hD : DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
      (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁)
      lab 1 t.E (plusRootLab ws t.hE (plusHidOn X r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1)) :
    CrossLayerReads (x :: Xs).length (fun m => (frZ r₀ t k z ((x :: Xs).length + vd.length +
        ((x :: Xs).length - 1 - m)) (𝐥𝐨 (dualLetter ((x :: Xs).getD m x)))).val)
      (dropReads (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ws c
        (i + (4 + Expr.arity eP + Expr.arity cupE) + o)) chiE)
      (dropLab (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ws c
        (i + (4 + Expr.arity eP + Expr.arity cupE) + o)) chiE (castSourceLabInv h₁ _ (lab z).2.2).2.1.2.1) := by
  obtain ⟨δ, pk, ω⟩ := k
  dsimp only at hk hmem hD hfr ⊢
  subst hk
  have hfam := mem_family_of_mem_plusDiscList hmem
  obtain ⟨hsub, -⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  dsimp only at hsub
  have hKD := plusCross_chi_kindDrops X t hws hc (k := (Disc.wrap p (x :: Xs) chi da, pk, ω)) hsub rfl hshape
    eP cupE chiE ed h₁ hχ hD
  refine layerReads_of_eq_heq (dropReads_eq_readDropK _ _ chiE hKD).symm
    (dropLab_heq_readDropKLab _ _ chiE _ hKD).symm ?_
  let nsF : ℕ → ℕ := fun m => (frZ r₀ t (Disc.wrap p (x :: Xs) chi da, pk, ω) z
    ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)) (𝐥𝐨 (dualLetter ((x :: Xs).getD m x)))).val
  show LayerReads (crossReadsPat (x :: Xs).length nsF) _ _
  subst hws
  have hact : ∀ t', plusAct X (routeTyping X) (concExtra X) t' 1 = 1 := plusAct_unit X (routeTyping X) (concExtra X)
  have hl : (concreteCat X).Listed (x :: Xs) := fun a ha => (hXs a ha).1
  have hlp := listed_port_of_shape X r₀.program hshape
  -- the crossings and the wrap in the closed expression
  have hsubX : (Δ.term (𝐊 r₀)).sub (pk ++ [Step.compR, Step.compL, Step.tens_l]) = some chi := by
    rw [sub_path hsub]
    simp [Disc.term, Term.sub]
  have hcs := compressedSub_flatten (Cat := concreteCat X) (ws := r₀.program) hsubX
  rw [← hc] at hcs
  have hp := compressedSub_flatten (Cat := concreteCat X) (ws := r₀.program) hsub
  rw [← hc] at hp
  have hoff : offAt t.E (pk ++ [Step.compR, Step.compL, Step.tens_l]) = o + (4 + Expr.arity eP + Expr.arity cupE) := by
    rw [(hD.offAt_append _).1]
    simp only [offAt, offAt_castSource, offAt_nil, Expr.arity]
    omega
  have hbaseχ : compressedBase c (pk ++ [Step.compR, Step.compL, Step.tens_l]) 0 = compressedBase c pk 0 +
      leafCount (CExpr.tensor ((concreteCat X).idPorts r₀.program
        (Section14Composite.leafPorts (concreteCat X) r₀.program p))
        ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs)))) := by
    refine (compressedBase_append_at _ hp 0).trans ?_
    simp only [Disc.term, flatten, compressedBase]
    rfl
  simp only [Disc.term, dualStr_eq] at hp
  obtain ⟨iW, vbW, lW, hposW⟩ := posAtL_of_compressedSub
    (outPC (𝐓𝐋𝐔) (𝐗) ((concreteCat X).plusProgram r₀.program)) 1 hp
  have hbW := hposW.wireBands (T := 𝐓𝐋𝐔) (code := textLabelCode (𝐓𝐃)) (act := plusAct X (routeTyping X) (concExtra X))
    (inProgram := inPC (𝐓𝐋𝐔) (𝐗) ((concreteCat X).plusProgram r₀.program)) (X := 𝐗)
    (ws := (concreteCat X).plusProgram r₀.program) (passes := plusPasses ((concreteCat X).plusProgram r₀.program))
    (y := List.ofFn (plusCodes ((concreteCat X).plusProgram r₀.program) t.hE z))
  have hposχ := hposW.compR.compL.tens_l
  -- lengths
  have hTP := typed_lengths (X := 𝐗) _ 0 ⟨eP, [], heP⟩
  have hTχ := typed_lengths (X := 𝐗) _ 0 ⟨chiE, pχ, hχ⟩
  have hlb : (bandLeftW (𝐥𝐨) (x :: Xs)).length = (x :: Xs).length := by simp [bandLeftW]
  have hlenP := length_idPorts_leafPorts (concreteCat X) r₀.program hlp
  have hwP : wP'.length = p.length := hTP.2.symm.trans (hlenP 0).2
  have hinχ : inLen ((concreteCat X).plusProgram r₀.program) (flatten (concreteCat X) r₀.program chi) =
      wP'.length + (x :: Xs).length := (length_runSrc _ _ 0).symm.trans (hTχ.1.trans (by rw [List.length_append, hlb]))
  rw [hwP] at hinχ
  have hlenY : (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs)).length = (x :: Xs).length := by
    simp [Section14Composite.leafPorts]
  have hp1 : ∀ w ∈ Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs),
      (portWordAt ((concreteCat X).plusProgram r₀.program) w).length = 1 := by
    intro w hw
    simp only [Section14Composite.leafPorts, List.mem_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) r₀.program a (hl a ha)]
  -- the wire from the cup of the letter `u` into the crossings
  have hleft : ∀ u < (x :: Xs).length, ∃ S, ((runSrc ((concreteCat X).plusProgram r₀.program)
      (flatten (concreteCat X) r₀.program chi) (compressedBase c pk 0 + leafCount (CExpr.tensor
        ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p))
        ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs)))))).map
          Prod.fst)[p.length + u]? = some S ∧
      WireMove (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐓𝐃)) (plusAct X (routeTyping X) (concExtra X))
        (inPC (𝐓𝐋𝐔) (𝐗) ((concreteCat X).plusProgram r₀.program)) (outPC (𝐓𝐋𝐔) (𝐗) ((concreteCat X).plusProgram r₀.program))
        (𝐗) ((concreteCat X).plusProgram r₀.program) (plusPasses ((concreteCat X).plusProgram r₀.program)) 1 c
        (List.ofFn (plusCodes ((concreteCat X).plusProgram r₀.program) t.hE z))
        (compressedBase c pk 0 + leafCount ((concreteCat X).idPorts r₀.program
          (Section14Composite.leafPorts (concreteCat X) r₀.program p)) + 2 * u, 0) S 1 := by
    intro u hu
    exact hbW.crossWrap_left (concreteCat X) r₀.program ((concreteCat X).plusProgram r₀.program) hact hp1
      ((hlenP _).2) (occless_chi_of_shape X r₀.program hshape) (occless_idPorts _ _ _)
      (by rw [hlenY]; exact hinχ.ge) (by rw [hlenY]; exact hu)
  -- the strands of the string at the cups and caps of the crossings
  have hpwY : ∀ qq : ℕ × Bool, (concreteCat X).pws r₀.program [qq] = x :: Xs →
      portWordAt ((concreteCat X).plusProgram r₀.program) qq = x :: Xs := fun qq h => by
    simpa [PlusCatalogue.pws] using h
  have hncY := plusCross_nc_word_rd X hXs hold
  have hwire : ∀ o' qq, ((o', CExpr.cup qq) ∈ leavesFrom (flatten (concreteCat X) r₀.program chi)
        (compressedBase c pk 0 + leafCount (CExpr.tensor ((concreteCat X).idPorts r₀.program
          (Section14Composite.leafPorts (concreteCat X) r₀.program p))
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs))))) ∨
      (o', CExpr.cap qq) ∈ leavesFrom (flatten (concreteCat X) r₀.program chi)
        (compressedBase c pk 0 + leafCount (CExpr.tensor ((concreteCat X).idPorts r₀.program
          (Section14Composite.leafPorts (concreteCat X) r₀.program p))
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs)))))) →
      (portWordAt ((concreteCat X).plusProgram r₀.program) qq ++
        WordNode.dualWord (portWordAt ((concreteCat X).plusProgram r₀.program) qq)).all (fun a => !(𝐏𝐜) (𝐥𝐨 a)) = true →
      ∀ u < (portWordAt ((concreteCat X).plusProgram r₀.program) qq).length,
        u < (x :: Xs).length ∧
        WireMove (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐓𝐃)) (plusAct X (routeTyping X) (concExtra X))
          (inPC (𝐓𝐋𝐔) (𝐗) ((concreteCat X).plusProgram r₀.program)) (outPC (𝐓𝐋𝐔) (𝐗) ((concreteCat X).plusProgram r₀.program))
          (𝐗) ((concreteCat X).plusProgram r₀.program) (plusPasses ((concreteCat X).plusProgram r₀.program)) 1 c
          (List.ofFn (plusCodes ((concreteCat X).plusProgram r₀.program) t.hE z))
          (compressedBase c pk 0 + leafCount ((concreteCat X).idPorts r₀.program
            (Section14Composite.leafPorts (concreteCat X) r₀.program p)) + 2 * u, 0) (o', u) 1 := by
    intro o' qq hmem' hnc u hu'
    rcases hshape with ⟨s, q', rfl, rfl, hY⟩ | ⟨oR, oL, q', rfl, rfl, hY⟩
    · have hqb : q'.1 < (concreteCat X).n1 r₀.program := hq q' (Or.inl ⟨s, rfl⟩)
      rcases leaves_chiTerm_cupCap hmem' with rfl | ⟨rfl, ho'⟩
      · rw [colourPort_not_kept X r₀.program s false] at hnc; cases hnc
      · have huY : u < (x :: Xs).length := by rwa [hpwY _ hY] at hu'
        obtain ⟨hs0, c1, c1', c2, c2'⟩ := wire_chiTerm_capCup (T := 𝐓𝐋𝐔) (code := textLabelCode (𝐓𝐃))
          (inProgram := inPC (𝐓𝐋𝐔) (𝐗) ((concreteCat X).plusProgram r₀.program)) (X := 𝐗)
          (y := List.ofFn (plusCodes ((concreteCat X).plusProgram r₀.program) t.hE z)) hact hqb hposχ hu'
        obtain ⟨S, hS, hw⟩ := hleft u huY
        have h3 : (Section14Composite.detPort (concreteCat X) s).length = 3 := rfl
        rw [h3] at hS
        obtain rfl := Option.some.inj (hS.symm.trans hs0)
        refine ⟨huY, ?_⟩
        rcases ho' with rfl | rfl | rfl | rfl
        · have hh := hw.trans c1'
          rw [mul_one] at hh
          exact hh
        · have hh := hw.trans c1
          rw [mul_one] at hh
          exact hh
        · have hh := hw.trans c2'
          rw [mul_one] at hh
          exact hh
        · have hh := hw.trans c2
          rw [mul_one] at hh
          exact hh
    · by_cases hnn : oR = none ∧ oL = none
      · obtain ⟨rfl, rfl⟩ := hnn
        simp only [Section14Composite.rotChi, Section14Composite.sideChi, flatten, leavesFrom, List.mem_append] at hmem'
        have hI := cupCap_not_mem_idPorts (Cat := concreteCat X) (ws₀ := r₀.program)
        rcases hmem' with ((h | h) | (h | h)) | ((h | h) | (h | h)) <;>
          first | exact absurd h (hI _ _ _ _).1 | exact absurd h (hI _ _ _ _).2
      · have hqb : q'.1 < (concreteCat X).n1 r₀.program := hq q' (Or.inr ⟨oR, oL, rfl, by
          by_contra hc'; push Not at hc'; exact hnn hc'⟩)
        have hqq : qq = q' := by
          have hm2 := hmem'
          simp only [Section14Composite.rotChi, flatten, leavesFrom, List.mem_append] at hm2
          have hI := cupCap_not_mem_idPorts (Cat := concreteCat X) (ws₀ := r₀.program)
          have hsd : ∀ side o'' , ((o', CExpr.cup qq) ∈ leavesFrom (flatten (concreteCat X) r₀.program
              (Section14Composite.sideChi (concreteCat X) r₀.program q' side)) o'' ∨
              (o', CExpr.cap qq) ∈ leavesFrom (flatten (concreteCat X) r₀.program
              (Section14Composite.sideChi (concreteCat X) r₀.program q' side)) o'') → qq = q' := by
            intro side o'' hx
            rcases leaves_sideChi_cupCap hx with ⟨s', hs'⟩ | ⟨h', -⟩
            · rw [hs', colourPort_not_kept X r₀.program s' false] at hnc; cases hnc
            · exact h'
          rcases hm2 with ((h | h) | (h | h)) | ((h | h) | (h | h))
          · exact absurd h (hI _ _ _ _).1
          · exact hsd _ _ (Or.inl h)
          · exact hsd _ _ (Or.inl h)
          · exact absurd h (hI _ _ _ _).1
          · exact absurd h (hI _ _ _ _).2
          · exact hsd _ _ (Or.inr h)
          · exact hsd _ _ (Or.inr h)
          · exact absurd h (hI _ _ _ _).2
        subst hqq
        have huY : u < (x :: Xs).length := by rwa [hpwY _ hY] at hu'
        have hlist : (concreteCat X).Listed ((concreteCat X).pws r₀.program [qq]) := by rw [hY]; exact hl
        obtain ⟨S₀, hS₀, hall⟩ := wire_rotChi_capCup (T := 𝐓𝐋𝐔) (code := textLabelCode (𝐓𝐃))
          (inProgram := inPC (𝐓𝐋𝐔) (𝐗) ((concreteCat X).plusProgram r₀.program)) (X := 𝐗)
          (y := List.ofFn (plusCodes ((concreteCat X).plusProgram r₀.program) t.hE z)) hact hqb hlist hposχ hu'
        obtain ⟨S, hS, hw⟩ := hleft u huY
        obtain rfl := Option.some.inj (hS.symm.trans hS₀)
        obtain ⟨-, hw'⟩ := hall o' qq hmem' (fun s' hs' => by
          rw [hs', colourPort_not_kept X r₀.program s' false] at hnc; cases hnc)
        have hh := hw.trans hw'
        rw [mul_one] at hh
        exact ⟨huY, hh⟩
  -- the kept readers of the crossings
  have hPc : ∀ s c', (𝐏𝐜) (𝐥𝐨 ((concreteCat X).colourLetter s c')) = true := fun s c' =>
    colF_colourLetter (Cat := concreteCat X) s c'
  have hKL : KeptLeaves (S := (𝐔).signature) ((concreteCat X).plusProgram r₀.program) (𝐥𝐨) (𝐏𝐜) (𝐗)
      (flatten (concreteCat X) r₀.program chi) := by
    rcases hshape with ⟨s, q', rfl, rfl, hY⟩ | ⟨oR, oL, q', rfl, rfl, hY⟩
    · exact keptLeaves_chiTerm X (hq q' (Or.inl ⟨s, rfl⟩)) (by rw [hpwY _ hY]; exact hncY) s
    · by_cases hnn : oR = none ∧ oL = none
      · obtain ⟨rfl, rfl⟩ := hnn
        exact ⟨⟨keptLeaves_idPorts X r₀.program _, keptLeaves_idPorts X r₀.program _⟩,
          keptLeaves_idPorts X r₀.program _, keptLeaves_idPorts X r₀.program _⟩
      · exact keptLeaves_rotChi X (hq q' (Or.inr ⟨oR, oL, rfl, by
          by_contra hc'; push Not at hc'; exact hnn hc'⟩)) (by rw [hpwY _ hY]; exact hncY) oR oL
  have hsnd : ∃ kk, (keptStrands (S := (𝐔).signature) ((concreteCat X).plusProgram r₀.program) (𝐥𝐨) (𝐏𝐜)
      (flatten (concreteCat X) r₀.program chi) (compressedBase c (pk ++ [Step.compR, Step.compL, Step.tens_l]) 0)).map
        Prod.snd = (List.replicate kk (crossBlock (x :: Xs).length)).flatten := by
    rcases hshape with ⟨s, q', rfl, rfl, hY⟩ | ⟨oR, oL, q', rfl, rfl, hY⟩
    · refine ⟨2, ?_⟩
      have h2 := keptStrands_chiTerm_snd (Cat := concreteCat X) (ws₀ := r₀.program) (lo := 𝐥𝐨) (Pk := 𝐏𝐜) hPc
        (q := q') (by rw [hpwY _ hY]; exact hncY) s (compressedBase c (pk ++ [Step.compR, Step.compL, Step.tens_l]) 0)
      rw [hpwY _ hY] at h2
      exact h2
    · have h2 := keptStrands_rotChi (Cat := concreteCat X) (ws₀ := r₀.program) (lo := 𝐥𝐨) (Pk := 𝐏𝐜) hPc
        (q := q') (by rw [hpwY _ hY]; exact hncY) oR oL (compressedBase c (pk ++ [Step.compR, Step.compL, Step.tens_l]) 0)
      rw [hpwY _ hY] at h2
      exact ⟨_, h2⟩
  obtain ⟨hL, hlen⟩ := keptReads_of_turns X (routeTyping X) (concExtra X) _ (𝐏𝐜) plusTabTurns
    (fun st => nsF st.2) (valsAt t.E (plusRootLab _ t.hE (plusHidOn X r₀ t) z))
    (fun m => (wordCoords _ (𝐗) (plusWp X (routeTyping X) (concExtra X) _) c)[m]?)
    (turnLetters (𝐗) _ (𝐜𝐮) plusTabTurns c 0 0) _ hχ ((castSourceLabInv h₁ _ (lab z).2.2).2.1.2.1)
    (compressedTurnBase (nTurns (𝐗) _ (𝐜𝐮)) c (pk ++ [Step.compR, Step.compL, Step.tens_l]))
    (compressedBase c (pk ++ [Step.compR, Step.compL, Step.tens_l]) 0) (o + (4 + Expr.arity eP + Expr.arity cupE))
    hKL
    (fun j hj => by
      dsimp only at hj ⊢
      have hlt : j + (4 + Expr.arity eP + Expr.arity cupE) < Expr.arity (wrapYE eP cupE
          (idsE (bandLeftW (𝐥𝐨) (x :: Xs))) (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁) := by
        simp only [Expr.arity, arity_castSource'] at hj ⊢
        omega
      rw [← wrapYE_vals_chi X eP cupE chiE ed h₁ (lab z) hj, ← (hD.labShift z).2 _ hlt]
      congr 1; omega)
    (fun m j hm => by
      have := compressedSub_wordCoord hcs t.hE hm
      refine this.trans ?_
      dsimp only
      erw [hoff]; congr 1; omega)
    (fun y hy => compressedSub_turnLetter_at (tb := 0) (o := 0) hcs (by rw [Nat.zero_add]; exact hy))
    (fun o' qq hq' hnc u m C hu hT hW => by
      rw [hbaseχ] at hq'
      obtain ⟨huY, hw⟩ := hwire o' qq hq' hnc u hu
      exact plusCross_key_name_rd X rfl h hv hfront hd hpair hc hmem hone hlink rfl hXs hold frZ hfr hdom
        hed hχ heP huY hw hT hW)
  refine readDropK_layer _ chiE _ (fun m s' hm => ?_)
  rw [hL m s' hm]
  obtain ⟨kk, hk'⟩ := hsnd
  have hml : m < (keptStrands (S := (𝐔).signature) ((concreteCat X).plusProgram r₀.program) (𝐥𝐨) (𝐏𝐜)
      (flatten (concreteCat X) r₀.program chi) (compressedBase c (pk ++ [Step.compR, Step.compL, Step.tens_l]) 0)).length := by
    have h1 := (List.getElem?_eq_some_iff.mp hm).1
    rw [hlen] at h1
    exact h1
  exact crossReadsPat_of_kept nsF kk _ hk' hml

end SymPlGH.Paper.Section14Record
