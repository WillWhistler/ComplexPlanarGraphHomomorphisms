module

public import SymPlGH.Paper.Section14PlusFacNames
public import SymPlGH.Paper.Section14PlusFacLetter
public import SymPlGH.Paper.Section14PlusCrossReadsKey

/-! The readers at a crossing wrap only use the route domain. -/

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

attribute [local irreducible] routeKeyData plusCore plusTD

set_option maxHeartbeats 32000000 in
/-- **Every turn reached with no move from the cup of the letter `u` of a crossing wrap at a key reads the front
number of the right end of the letter `u`** (Lemma 14.47, at the closed disc). -/
theorem plusCross_key_name_rd {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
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
    (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} →
      (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
    (hfr : ∀ z, frZ r₀ t k z =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) z)
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    {wP wP' up vd : List (Fin (𝐔).letters)} {eP : Expr (𝐔).signature wP wP'}
    {chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) (x :: Xs)) (bandLeftW (𝐥𝐨) (x :: Xs) ++ up)}
    {ed : Expr (𝐔).signature up vd} {pd pχ : List ℕ}
    (hed : CExpr.expandVars (𝐗) ws (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd))
    (hχ : CExpr.expandVars (𝐗) ws (flatten (concreteCat X) r₀.program chi) = some (⟨_, _, chiE⟩, pχ))
    (heP : CExpr.expandVars (𝐗) ws
      ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) =
        some (⟨wP, wP', eP⟩, []))
    {u : ℕ} (hu : u < (x :: Xs).length) {v : ℕ × ℕ} {n C : ℕ}
    (hw : WireMove (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐓𝐃)) (plusAct X (routeTyping X) (concExtra X))
      (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c (List.ofFn (plusCodes ws t.hE z))
      (compressedBase c k.2.1 0 + leafCount ((concreteCat X).idPorts r₀.program
        (Section14Composite.leafPorts (concreteCat X) r₀.program p)) + 2 * u, 0) v 1)
    (hvt : (v, n) ∈ turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns c 0 0)
    (hn : (wordCoords ws (𝐗) (plusWp X (routeTyping X) (concExtra X) ws) c)[n]? = some C) :
    valsAt t.E (plusRootLab ws t.hE (plusHidOn X r₀ t) z) C =
      (frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - u))
        (𝐥𝐨 (dualLetter ((x :: Xs).getD u x)))).val := by
  subst hws
  subst hc
  have hR : CExpr.expandVars (𝐗) ((concreteCat X).plusProgram r₀.program)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps) := t.hE
  rw [hfr z]
  obtain ⟨δ, pk, ω⟩ := k
  dsimp only at hk hmem hw ⊢
  subst hk
  have hfam := mem_family_of_mem_plusDiscList hmem
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  have hp := compressedSub_flatten (Cat := concreteCat X) (ws := r₀.program) hsub
  have hs' : (Δ.term (𝐊 r₀)).sub (pk ++ wrapSteps) = some (da.term (𝐊 r₀)) := by
    rw [sub_path hsub]; simp [Disc.term, Term.sub, wrapSteps]
  obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h (partsDen_at_sub hd hs') hvk.1
  have hvd : vd = (da.front (𝐊 r₀)).map (𝐥𝐨) := congrArg (fun y => y.1.2.1) (Option.some.inj (hed.symm.trans h₀))
  have hfk := plusFrontKinds_keys_on X r₀ h leaf hv hfront hd hpair hR hmem
  have hwf : ((Disc.wrap p (x :: Xs) chi da).front (𝐊 r₀)).map (𝐗).letterOf =
      bandLeftW (𝐥𝐨) (x :: Xs) ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)) := by
    rw [hvd, bandRightW_eq_reverse]
    simp [Disc.front, dualStr_eq, WordNode.dualWord, bandLeftW, List.map_reverse]
    exact ⟨rfl,rfl⟩
  have hfk' : FrontKinds (𝐓𝐋𝐔) t.E 1 ω.1
      (bandLeftW (𝐥𝐨) (x :: Xs) ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs)))
      (plusKeyFrontVars X r₀ t.E leaf Δ pk) := hwf ▸ hfk
  have hF := plusKeyFrontVars_feeds_on X r₀ t z h leaf hv hfront hd hpair rfl (mem_plusDiscList.mp hmem).1
  simp only [Disc.term, dualStr_eq] at hp hF
  have hl : (concreteCat X).Listed (x :: Xs) := fun a ha => (hXs a ha).1
  have hld := plusCross_listed_dualWord X hXs
  have hTP := typed_lengths (X := 𝐗) _ 0 ⟨eP, [], heP⟩
  have hTχ (o' : ℕ) := typed_lengths (X := 𝐗) _ o' ⟨chiE, pχ, hχ⟩
  have hTd (o' : ℕ) := typed_lengths (X := 𝐗) _ o' ⟨ed, pd, hed⟩
  have hlb : (bandLeftW (𝐥𝐨) (x :: Xs)).length = (x :: Xs).length := by simp [bandLeftW]
  have key := plusCross_letter_name_rd X (hE := t.hE) (r₀ := r₀) rfl hone hlink hdom hp (List.cons_ne_nil _ _) hl hld hold
    (np := wP'.length) (nb := up.length) (vd := vd)
    (fun t' => by rw [(length_runSrc_runTgt_offset _ t' 0).2]; exact hTP.2)
    ((length_runSrc _ _ 0).symm.trans ((hTχ 0).1.trans (by rw [List.length_append, hlb])))
    (fun t' => by rw [(hTχ t').2, List.length_append, hlb])
    ((length_runSrc _ _ 0).symm.trans (hTd 0).1) (fun t' => (hTd t').2)
    hF hfk' hu hw hvt hn
  rw [plusRoot_val_turn_rd X hdom hn, key]
  have hgd : (x :: Xs).getD u x = (x :: Xs)[u] := by
    rw [List.getD_eq_getElem _ _ hu]
  rw [hgd]
  rfl

set_option maxHeartbeats 32000000 in
/-- **The readers of the nested read cups of a crossing wrap read the right-end numbers** (Lemma 14.36, Lemma 14.47):
at a key whose disc is a crossing wrap `.wrap p (x :: Xs) χ da` by a string of old letters, at a closed text with one
label per run and every turn letter off the colour wires linked to a variable, with the names of the runs and the
front numbers `frZ` of the key at its front variables, at every disc standing at the position of the key and a tuple
in the route domain, with the readers at the colour turns replaced, the readers of the read cup of the letter `k` read the number
of the right end of the letter `k`, at the front place `|x :: Xs| + |vd| + (|x :: Xs| - 1 - k)`. -/
theorem plusCrossCupReads_of_disc_rd {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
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
    CupLayerReads (fun m => (frZ r₀ t k z ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m))
        (𝐥𝐨 (dualLetter ((x :: Xs).getD m x)))).val)
      (dropReads (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ws c
        (i + (2 + Expr.arity eP) + o)) cupE)
      (dropLab (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ws c
        (i + (2 + Expr.arity eP) + o)) cupE (lab z).2.1.2.2) := by
  obtain ⟨δ, pk, ω⟩ := k
  dsimp only at hk hmem hD hfr ⊢
  subst hk
  -- the position of the key and the drop by kind
  have hfam := mem_family_of_mem_plusDiscList hmem
  obtain ⟨hsub, -⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  dsimp only at hsub
  have hKD := plusCross_cupE_kindDrops X t hws hc (k := (Disc.wrap p (x :: Xs) chi da, pk, ω)) hsub rfl
    eP cupE chiE ed h₁ hC hD
  refine layerReads_of_eq_heq (dropReads_eq_readDropK _ _ cupE hKD).symm
    (dropLab_heq_readDropKLab _ _ cupE _ hKD).symm ?_
  refine readDropK_layer _ cupE _ ?_
  -- the kept readers read the names at their cups
  let nsF : ℕ → ℕ := fun m => (frZ r₀ t (Disc.wrap p (x :: Xs) chi da, pk, ω) z
    ((x :: Xs).length + vd.length + ((x :: Xs).length - 1 - m)) (𝐥𝐨 (dualLetter ((x :: Xs).getD m x)))).val
  show LayerReadsAt _ (fun m => nsF (m / 2)) _ _
  have hY : (x :: Xs) ≠ [] := List.cons_ne_nil _ _
  have hl : (concreteCat X).Listed (x :: Xs) := fun a ha => (hXs a ha).1
  subst hws
  have hsubC : (Δ.term (𝐊 r₀)).sub (pk ++ [Step.compL, Step.tens_r]) =
      some (Term.atom ((plusKinds (concreteCat X) r₀.program).cup (x :: Xs))) := by
    rw [sub_path hsub]
    simp [Disc.term, Term.sub]
  have hcs := compressedSub_flatten (Cat := concreteCat X) (ws := r₀.program) hsubC
  rw [← hc] at hcs
  have hoff : offAt t.E (pk ++ [Step.compL, Step.tens_r]) = o + (2 + Expr.arity eP) := by
    rw [(hD.offAt_append _).1]
    simp only [offAt, offAt_nil]
    omega
  have hbase : compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0 = compressedBase c pk 0 +
      leafCount ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) := by
    have hp := compressedSub_flatten (Cat := concreteCat X) (ws := r₀.program) hsub
    rw [← hc] at hp
    refine (compressedBase_append_at _ hp 0).trans ?_
    simp only [Disc.term, flatten, compressedBase]
    rfl
  have hks : (keptStrands (S := (𝐔).signature) ((concreteCat X).plusProgram r₀.program) (𝐥𝐨) (𝐏𝐜)
      ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs)))
      (compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0)).length =
        2 * (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs)).length ∧
      ∀ m < 2 * (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs)).length,
        (keptStrands (S := (𝐔).signature) ((concreteCat X).plusProgram r₀.program) (𝐥𝐨) (𝐏𝐜)
          ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs)))
          (compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0)).getD m (0, 0) =
        (compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0 + 2 * (m / 2), 0) := keptStrands_cupPorts (Cat := concreteCat X) (ws₀ := r₀.program) (lo := 𝐥𝐨) (Pk := 𝐏𝐜)
    (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs)) (fun w hw => by
      simp only [Section14Composite.leafPorts, List.mem_map] at hw
      obtain ⟨a, ha, rfl⟩ := hw
      exact ⟨by simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) r₀.program a (hXs a ha).1],
        plusCross_nc_leaf X r₀.program a (hXs a ha) (hold a ha)⟩)
    (compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0)
  obtain ⟨hL, hlen⟩ := keptReads_of_turns X (routeTyping X) (concExtra X) _ (𝐏𝐜) plusTabTurns
    (fun st => nsF ((st.1 - compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0) / 2))
    (valsAt t.E (plusRootLab _ t.hE (plusHidOn X r₀ t) z))
    (fun m => (wordCoords _ (𝐗) (plusWp X (routeTyping X) (concExtra X) _) c)[m]?)
    (turnLetters (𝐗) _ (𝐜𝐮) plusTabTurns c 0 0) _ hC ((lab z).2.1.2.2)
    (compressedTurnBase (nTurns (𝐗) _ (𝐜𝐮)) c (pk ++ [Step.compL, Step.tens_r]))
    (compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0) (o + (2 + Expr.arity eP))
    (keptLeaves_cupPorts X (wsr := r₀.program) (x :: Xs) hXs hold)
    (fun j hj => by
      dsimp only at hj ⊢
      have hlt : j + (2 + Expr.arity eP) < Expr.arity (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁) := by
        have h3 : Expr.arity (Expr.tensor eP cupE) < Expr.arity (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
            (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁) := by
          simp only [Expr.arity]; omega
        have h4 : Expr.arity (Expr.tensor eP cupE) = 1 + Expr.arity eP + Expr.arity cupE := rfl
        omega
      have h1 := (hD.labShift z).2 _ hlt
      have h2 : valsAt (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: Xs)))
          (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) (x :: Xs))) chiE ed h₁) (lab z) (j + (2 + Expr.arity eP)) =
          valsAt cupE (lab z).2.1.2.2 j := by
        rw [show j + (2 + Expr.arity eP) = (j + (1 + Expr.arity eP)) + 1 by omega,
          valsAt_comp_left _ _ _ (by simp only [Expr.arity]; omega), valsAt_tensor_right]
      rw [← h2, ← h1]
      congr 1; omega)
    (fun m j hm => by
      have := compressedSub_wordCoord hcs t.hE hm
      refine this.trans ?_
      dsimp only
      erw [hoff]; congr 1; omega)
    (fun y hy => compressedSub_turnLetter_at (tb := 0) (o := 0) hcs (by rw [Nat.zero_add]; exact hy))
    (fun o' qq hq hnc u m C hu hT hW => by
      obtain ⟨hcupL, hcapL⟩ := leaves_cupPorts_cup (concreteCat X) r₀.program
        (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs))
        (compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0) o' qq
      rcases hq with hq | hq
      · obtain ⟨j, hj, rfl, hqj⟩ := hcupL hq
        have hjY : j < (x :: Xs).length := by simpa [Section14Composite.leafPorts] using hj
        have hqq : qq = ((concreteCat X).leafAddr r₀.program ((x :: Xs)[j]), false) := by
          have h2 : (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs))[j]? =
              some ((concreteCat X).leafAddr r₀.program ((x :: Xs)[j]), false) := by
            unfold Section14Composite.leafPorts
            rw [List.getElem?_map, List.getElem?_eq_getElem hjY]
            rfl
          exact Option.some.inj (hqj.symm.trans h2)
        have hu0 : u = 0 := by
          rw [hqq] at hu
          simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) r₀.program _
            (hl _ (List.getElem_mem hjY))] at hu
          exact hu
        subst hu0
        have hname := plusCross_key_name_rd X rfl h hv hfront hd hpair hc hmem hone hlink rfl hXs hold frZ hfr hdom
          hed hχ heP hjY (v := (compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0 + 2 * j, 0))
          (by rw [← hbase]; exact WireMove.refl _) hT hW
        rw [hname]
        show _ = nsF _
        have hj2 : (compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0 + 2 * j -
            compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0) / 2 = j := by omega
        rw [hj2]
      · exact absurd hq hcapL)
  intro m s' hm
  have hml : m < 2 * (Section14Composite.leafPorts (concreteCat X) r₀.program (x :: Xs)).length := by
    have h1 := (List.getElem?_eq_some_iff.mp hm).1
    rw [hlen, hks.1] at h1
    exact h1
  rw [hL m s' hm]
  dsimp only
  rw [hks.2 m hml]
  have e1 : (compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0 + 2 * (m / 2) -
      compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0) / 2 = m / 2 := by omega
  show nsF _ = nsF _
  rw [e1]


end SymPlGH.Paper.Section14Record
