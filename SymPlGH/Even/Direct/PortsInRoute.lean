module

public import SymPlGH.Even.Direct.PortsInC
public import SymPlGH.Even.Direct.CapsOffRailsRoute
public import SymPlGH.Even.Direct.DerivedWords
public import SymPlGH.Even.Direct.Replay.ReplayDecoRanks
public import SymPlGH.Even.Direct.Route.RouteStartsRead
public import SymPlGH.Even.Direct.Route.RouteReadLetter

/-!
# The boundary words of the compressed expression of the route are old

Section 14 (the old names lie below the two strands; the currents are old), Lemma 14.37, Lemma 14.34.

At the respelled terminal state of the route, in the decorated replay of the route, the compressed expression has its
boundary words outside the island cores in any set of datum letters containing the datum letters of the old letters
(`routeCompress_portsInC`), when the owners of the terminal state have their port words outside the island cores and the
ends of their island cores in the old letters. The words of the ribbons of the rows are old letters
(`routeDeco_ribOld`); the compiled word at the address of a word of an owner recipe is that word
(`routeDeco_recipeWord`); the pieces of the cuts of a cap word are parts of it (`routeDeco_cutWords`); the coupon nodes
read the empty word or are occurrences on the words of their rows; the occurrences of the route are datum coupons on the
datum letters of their words (`routeNT_occOf`); the readers read the letters of the expansion
(`routeTableSide_readLetter`) at a letter of their pieces or at the default letter, which is old (`route_default_old`);
the occurrences of the owners read the empty word (`RouteOwnerShapes.occEmpty_respell`); and the closure coupons head
island cores (`couponExpr_routeClose`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A word of an owner recipe of a state is a recipe word of the state.** -/
alias mem_recipeAddrs_of := SymPlGH.Record.Direct.recipeAddrs_of_owner

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The default letter of a word is old**: the keys of the entrance table are not empty. -/
theorem route_default_old : ((0, false) : Letter).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  show 0 ∈ List.range (Fintype.card (EntranceTableKey D period phasePeriod DL DR))
  exact List.mem_range.mpr Fintype.card_pos

/-- **The words of the ribbons of the respelled terminal state are old letters** (Lemma 14.34), in the
decorated replay of the route. -/
theorem routeDeco_ribOld {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) :
    ∀ v ∈ (respellState p).1.2.2, ∀ q ∈ v.2, ∀ a ∈ ((routeDeco X p).words (respellState p)).word
      ((routeDeco X p).addrOf (respellState p) q.1), a.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  intro v hv q hq a ha
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hrib := hT'.wellFormed.ports _ hv q hq
  rw [routeDeco_ribbonWord X p hT'.history hrib] at ha
  exact hT'.oldLetters q.1 hrib a ha

/-- **The compiled word at the address of a recipe word is the recipe word** (Lemma 14.34): the decorated replay
carries the labelled recipe words. -/
theorem routeDeco_recipeWord {p : MacroState} {w : ℕ} (hw : w ∈ recipeAddrs (respellState p)) :
    ((routeDeco X p).words (respellState p)).word ((routeDeco X p).raOf (respellState p) w) =
      (respellState p).1.1.word w := by
  show (eraseDecorated (compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p))).word
      (derivedRa (fun _ => routeRecipeDatum X p) (respellState p) w) = _
  rw [← word_eraseDecorated, word_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) hw, List.map_map]
  exact map_fst_recipeLabelled _ _ _

/-- **The pieces of a cut of a recipe word are parts of the word** (Lemma 14.34): the prefix before the cut, the letter
at the cut and the suffix after it. -/
theorem routeDeco_cutWords {p : MacroState} {w : ℕ} (hw : w ∈ recipeAddrs (respellState p))
    {c : ℕ × ℕ × ℕ × ℕ} (hc : c ∈ (routeDeco X p).cutsAt (respellState p) w) :
    ∀ a ∈ ((routeDeco X p).words (respellState p)).word c.2.1 ++
      ((routeDeco X p).words (respellState p)).word c.2.2.1 ++ ((routeDeco X p).words (respellState p)).word c.2.2.2,
        a ∈ (respellState p).1.1.word w := by
  obtain ⟨k, t⟩ := c
  obtain ⟨e1, e2, e3⟩ := words_derivedCutsAt (fun _ => routeRecipeDatum X p) (respellState p) hw hc
  intro a ha
  change a ∈ (compressWords (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).word t.1 ++
    (compressWords (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).word t.2.1 ++
    (compressWords (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).word t.2.2 at ha
  rw [e1, e2, e3] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_of_mem_take ha
    · exact List.mem_of_mem_take (List.mem_of_mem_drop ha)
  · exact List.mem_of_mem_drop ha

/-- **The boundary words of the compressed expression of the respelled terminal state of the route outside its island
cores are old** (Lemmas 14.34 and 14.37), in the decorated replay of the route, at an island test passing
every composite headed by a closure coupon of the route: they lie in every set of datum letters containing the datum
letters of the old letters, when the owners of the terminal state have their port words outside the island cores and
the ends of their island cores in the old letters. -/
theorem routeCompress_portsInC {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (hs : routeShapes X p) (closeL : ℕ → Bool)
    (hclose : ∀ l, (routeTable X (routeTyping X)).coreClose l = true → closeL l = true)
    (good₀ : Fin (routeRd X).letters → Prop)
    (hX : ∀ x : Letter, x.1 ∈ (routeTable X (routeTyping X)).oldLetters → good₀ ((routeEx X).letterOf x))
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.PortsIn (routeTable X (routeTyping X)).coreClose p.1.1
      (fun a => a.1 ∈ (routeTable X (routeTyping X)).oldLetters))
    (hends : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CoreEnds (routeTable X (routeTyping X)).coreClose p.1.1
      (fun a => a.1 ∈ (routeTable X (routeTyping X)).oldLetters)) :
    CExpr.PortsInC (isIslandC closeL) (routeEx X) ((routeDeco X p).words (respellState p)) good₀
      (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf
        (cutCapsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt) (respellState p)) := by
  have hdual : ∀ a : Letter, a.1 ∈ (routeTable X (routeTyping X)).oldLetters →
      (dualLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters := fun _ h => h
  have hrl : ∀ a : Letter, a.1 ∈ (routeTable X (routeTyping X)).oldLetters →
      good₀ ((routeTableSide X).NT.readLetter a) := by
    intro a h
    rw [routeTableSide_readLetter X]
    exact hX a h
  have hin : ∀ l u v k, (routeTableSide X).NT.occOf l u v = some k →
      (∀ a ∈ u, a.1 ∈ (routeTable X (routeTyping X)).oldLetters) → ∀ b ∈ (routeRd X).signature.input k, good₀ b := by
    intro l u v k h hu b hb
    rw [(routeNT_occOf X h).1] at hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact hX x (hu x hx)
  have hout : ∀ l u v k, (routeTableSide X).NT.occOf l u v = some k →
      (∀ a ∈ v, a.1 ∈ (routeTable X (routeTyping X)).oldLetters) → ∀ b ∈ (routeRd X).signature.output k, good₀ b := by
    intro l u v k h hv b hb
    rw [(routeNT_occOf X h).2.1] at hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact hX x (hv x hx)
  have hown' := PortsInAt.respell hown hT.wellFormed.recipes
  have hends' := CoreEndsAt.respell hends hT.wellFormed.recipes
  have hocc := hs.occEmpty_respell hT.wellFormed.recipes
  have hrib := routeDeco_ribOld X hT hprobes
  have h0 : ∀ a ∈ ((routeDeco X p).words (respellState p)).word 0,
      a.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    intro a ha
    have hz : ((routeDeco X p).words (respellState p)).word 0 = [] := by
      show (eraseDecorated (compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr
        (respellState p))).word 0 = []
      rw [← word_eraseDecorated, word_compressDeco_zero]
      rfl
    rw [hz] at ha
    cases ha
  refine portsInC_compressReplayC _ (fun a => a.1 ∈ (routeTable X (routeTyping X)).oldLetters) good₀ (routeEx X)
    hX hdual (route_default_old X) _ _ _ _ _ _ _
    (fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) (respellState p) s.1) ?_ hrib
  intro v hv
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      show CExpr.PortsInC (isIslandC closeL) (routeEx X) _ good₀
        (nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X)) (respellState p).1.1
          ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p))
          ((routeDeco X p).raOf (respellState p)) (.inl l, row))
      unfold nodeExpr
      dsimp only
      split_ifs
      · rw [routeTableSide_listOneNode X]
        exact boundaryIn_identity _ _ hX (q := (0, false)) h0
      · split
        · rename_i k hk
          have hk' : (routeTableSide X).NT.occOf l [] (rowWord ((routeDeco X p).words (respellState p))
              ((routeDeco X p).addrOf (respellState p)) row) = some k := hk
          obtain ⟨hI, hO, -⟩ := routeNT_occOf X hk'
          have hrow : ∀ a ∈ rowWord ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p))
              row, a.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
            intro a ha
            obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
            exact portWordAt_in _ hdual (hrib _ hv q hq) q.2 a ha
          have hI' : ∀ b ∈ (routeRd X).signature.input k, good₀ b := by
            rw [hI]
            intro b hb
            exact absurd hb List.not_mem_nil
          have hO' : ∀ b ∈ (routeRd X).signature.output k, good₀ b := by
            rw [hO]
            intro b hb
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
            exact hX x (hrow x hx)
          refine CExpr.portsInC_comp ?_ (CExpr.portsInC_comp ?_ ?_)
          · exact boundaryIn_select _ _ hI'
          · exact boundaryIn_occ _ _ hI' hO'
          · exact boundaryIn_select _ _ hO'
        · exact boundaryIn_identity _ _ hX (q := (0, false)) h0
  | inr r =>
      exact portsInC_recipeC (isIslandC closeL) (routeEx X) _ hX hdual (route_default_old X)
        (routeTable X (routeTyping X)).coreClose (respellState p).1.1 (routeTableSide X).NT hrl hin hout _ _
        (fun l _ _ g hl => by
          show isIslandC closeL (.comp (couponExpr ((routeCouponsAt X (routeTyping X)).routeCoreNodeTables
            (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
            (routeTable X (routeTyping X)).transportLabel (routeTable X (routeTyping X)).islandLabel) _ l _ _) g) = true
          rw [couponExpr_routeClose _ _ _ hl]
          exact hclose l hl) r
        (fun w hw a ha => (congrArg (fun l => a ∈ l) (routeDeco_recipeWord X (mem_recipeAddrs_of hv rfl hw))).mp ha)
        (fun w hw c hc => routeDeco_cutWords X (mem_recipeAddrs_of hv rfl (Expr.capAddrs_sub r w hw)) hc)
        (hocc _ hv r rfl) (hown' _ hv r rfl) (hends' _ hv r rfl)

end Route

end SymPlGH.Record.Direct
