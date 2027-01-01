module

public import SymPlGH.Paper.Section14PlusWrapCrossKindDrops
public import SymPlGH.Paper.Section14PlusCrossWrapEmptyChi
public import SymPlGH.Paper.Section14PlusDetachedHypsAt
public import SymPlGH.Paper.Section14PlusDetachedEqDup
public import SymPlGH.Paper.Section14WrapCrossChiWordExpand

/-!
# The crossings of a wrap by the empty string, with their colour readers replaced (Lemma 14.51)

At a crossing wrap of `D⁺` whose port `q` carries the empty string, every crossing of a colour wire with `q` is
expanded from identities, read cups and caps of the empty word, tables of the crossing of a colour with the empty word
(`[A] → [A]`), and the dual colour bent along the cup and the cap of the colour. With the readers of the colour letters
replaced, these are expressions of identities and colour snakes (`PlusSnakeShape`), which have typed right inverses.

* `NilOK`: every expansion of a compressed expression, its colour readers replaced, is of the shape
  `PlusSnakeShape`;
* `nilOK_comp`, `nilOK_tensor`, `nilOK_identity`, `nilOK_idPorts`, `nilOK_cup`, `nilOK_cap`, `nilOK_crossProgram`,
  `nilOK_crossDualExpr`: the pieces;
* `nilOK_flatten_of_shape`: **the crossings of a wrap by the empty string**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- A cast of the target keeps an expression of identities. -/
theorem idOnly_castTarget' {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) (he : Expr.IdOnly e) :
    Expr.IdOnly (SymPlGH.Record.Direct.castTarget h e) := by
  subst h; exact he

/-- Readers replaced by kind commute with a cast of the target. -/
theorem readDropK_castTgt (P : Fin n → Bool) {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    readDropK P (SymPlGH.Record.Direct.castTarget h e) = SymPlGH.Record.Direct.castTarget h (readDropK P e) := by
  subst h; rfl

theorem dropReads_id' (Q : ℕ → Bool) (w : List (Fin n)) : dropReads Q (Expr.id (S := S) w) = Expr.id w := rfl

/-- Casts of the source and the target keep an expression of identities after readers are replaced. -/
theorem idOnly_readDropK_casts (P : Fin n → Bool) {u u' v v' : List (Fin n)} (h : v = v') (h' : u = u')
    (e : Expr S u v) (he : Expr.IdOnly (readDropK P e)) :
    Expr.IdOnly (readDropK P (SymPlGH.Record.Direct.castTarget h (castSource h' e))) := by
  subst h h'; exact he

/-- **Replacing readers keeps an expression of identities.** -/
theorem dropReads_of_idOnly : ∀ (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v), Expr.IdOnly e →
    dropReads Q e = e
  | _, _, _, .coupon _, h => h.elim
  | _, _, _, .id _, _ => rfl
  | _, _, _, .read _, h => h.elim
  | Q, _, _, .comp f g, h => by
      rw [dropReads_comp, dropReads_of_idOnly _ f h.1, dropReads_of_idOnly _ g h.2]
  | Q, _, _, .tensor f g, h => by
      rw [dropReads_tensor, dropReads_of_idOnly _ f h.1, dropReads_of_idOnly _ g h.2]

/-- Readers replaced by kind in the dual colour passing a string. -/
theorem readDropK_crossDualXW (P : Fin n → Bool) {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n}
    (cA : OExpr S [] [c₁, c'₁]) (L : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) (kA : OExpr S [c'₀, c] []) :
    readDropK P (crossDualXW cA L kA) = crossDualXW (readDropK P cA) (readDropK P L) (readDropK P kA) := by
  simp only [crossDualXW, readDropK, readDropK_castSource]

/-- Every reader replaced in the dual colour passing a string. -/
theorem dropReads_true_crossDualXW {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n}
    (cA : OExpr S [] [c₁, c'₁]) (L : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) (kA : OExpr S [c'₀, c] []) :
    dropReads (fun _ => true) (crossDualXW cA L kA) =
      crossDualXW (dropReads (fun _ => true) cA) (dropReads (fun _ => true) L) (dropReads (fun _ => true) kA) := by
  simp only [crossDualXW, dropReads_comp, dropReads_tensor, dropReads_castSource, dropReads_id']

end Generic

section Nil

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (wsr : WordProgram)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐖" => (concreteCat X).plusProgram wsr
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐏𝐜" => plusColF X

/-- The colour bit of the letters of the expansion, as a predicate on its letters. -/
abbrev plusColF : Fin (𝐔).letters → Bool := colF (concreteCat X)

/-- **Every expansion of the compressed expression `c`, with the readers of its colour letters replaced, is assembled
from identities and colour snakes.** -/
def NilOK (c : CExpr (𝐔).signature) : Prop :=
  ∀ (E : Σ u v, OExpr (𝐔).signature u v) (ps : List ℕ), CExpr.expandVars (𝐗) (𝐖) c = some (E, ps) →
    PlusSnakeShape X (routeTyping X) (concExtra X) (readDropK (𝐏𝐜) E.2.2)

variable {X wsr}

theorem nilOK_comp {f g : CExpr (𝐔).signature} (hf : NilOK X wsr f) (hg : NilOK X wsr g) :
    NilOK X wsr (.comp f g) := by
  intro E ps h
  obtain ⟨u, v, w, e, e', pf, pg, h₁, h₂, rfl, -⟩ := expandVars_comp_inv h
  exact PlusSnakeShape.comp _ _ (hf _ _ h₁) (hg _ _ h₂)

theorem nilOK_tensor {f g : CExpr (𝐔).signature} (hf : NilOK X wsr f) (hg : NilOK X wsr g) :
    NilOK X wsr (.tensor f g) := by
  intro E ps h
  obtain ⟨u, v, u', v', e, e', pf, pg, h₁, h₂, rfl, -⟩ := expandVars_tensor_inv h
  exact PlusSnakeShape.tensor _ _ (hf _ _ h₁) (hg _ _ h₂)

theorem nilOK_identity (w : ℕ × Bool) : NilOK X wsr (.identity w) := by
  intro E ps h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact PlusSnakeShape.idOnly _ trivial

theorem nilOK_idPorts : ∀ ps : List (ℕ × Bool), NilOK X wsr ((concreteCat X).idPorts wsr ps)
  | [] => nilOK_identity _
  | [_] => nilOK_identity _
  | _ :: p' :: ps => nilOK_tensor (nilOK_identity _) (nilOK_idPorts (p' :: ps))

theorem plusExpandVars_cup_word {w : ℕ × Bool} {Z : Word} (hw : portWordAt (𝐖) w = Z)
    {rc : OExpr (𝐔).signature [] ((Z ++ WordNode.dualWord Z).map (𝐗).letterOf)} (hcup : (𝐗).cup Z = some rc) :
    CExpr.expandVars (𝐗) (𝐖) (.cup w) = some (⟨_, _, rc⟩, []) := by
  subst hw
  simp only [CExpr.expandVars]
  rw [hcup]
  rfl

theorem plusExpandVars_cap_word {w : ℕ × Bool} {Z : Word} (hw : portWordAt (𝐖) w = Z)
    {rk : OExpr (𝐔).signature ((WordNode.dualWord Z ++ Z).map (𝐗).letterOf) []} (hcap : (𝐗).cap Z = some rk) :
    CExpr.expandVars (𝐗) (𝐖) (.cap w) = some (⟨_, _, rk⟩, []) := by
  subst hw
  simp only [CExpr.expandVars]
  rw [hcap]
  rfl

theorem nilOK_cup {w : ℕ × Bool} (hw : portWordAt (𝐖) w = []) : NilOK X wsr (.cup w) := by
  intro E ps h
  rw [plusExpandVars_cup_word hw (rc := readCup (𝐥𝐨) (letterCupOf (𝐥𝐨) ((plusCore X (routeTyping X)
    (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))) []) rfl] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact PlusSnakeShape.idOnly _ (idOnly_readDropK _ _ (idOnly_readCup_nil X _ _ _ _))

theorem nilOK_cap {w : ℕ × Bool} (hw : portWordAt (𝐖) w = []) : NilOK X wsr (.cap w) := by
  intro E ps h
  rw [plusExpandVars_cap_word hw (rk := readCap (𝐥𝐨) (letterCapOf (𝐥𝐨) ((plusCore X (routeTyping X)
    (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))) []) (by
      show some (wordCapAt _ _ (fun _ => false) []) = _
      rw [wordCapAt_noRail]
      exact rfl)] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact PlusSnakeShape.idOnly _ (idOnly_readDropK _ _ (idOnly_readCap_nil X _ _ _ _))

/-- The colour bit of a colour letter of the expansion. -/
theorem colF_colourAt (s c : Bool) : (𝐏𝐜) (𝐥𝐨 (colourAt X (routeTyping X) s c)) = true := by
  have := colF_colourLetter (Cat := concreteCat X) s c
  cases c <;> exact this

/-- The crossing of the colour of a side with a port of the empty string: the table of the crossing of the colour with
the empty word. -/
theorem nilOK_crossProgram (s : Bool) {p : ℕ × Bool} (hp : p.1 < (concreteCat X).n1 wsr)
    (hw : portWordAt (𝐖) p = []) : NilOK X wsr ((concreteCat X).crossProgram wsr s false p) := by
  intro E ps h
  have hwn : (𝐖).word ((concreteCat X).portNode wsr p.1 p.2) = [] :=
    (word_portNode (Cat := concreteCat X) (ws := wsr) (q := p.1) (hq := hp) (b := p.2)).trans hw
  have h1 : portWordAt (𝐖) ((concreteCat X).catAddr wsr p.1 p.2 s false true, false) =
      [colourAt X (routeTyping X) s false] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (concreteCat X).word_catAddr wsr _ hp, hwn]
    rfl
  have h2 : portWordAt (𝐖) ((concreteCat X).catAddr wsr p.1 p.2 s false false, false) =
      [colourAt X (routeTyping X) s false] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (concreteCat X).word_catAddr wsr _ hp, hwn]
    rfl
  change ((𝐗).table (concreteCat X).crossLabel
    (portWordAt (𝐖) ((concreteCat X).catAddr wsr p.1 p.2 s false true, false))
    (portWordAt (𝐖) ((concreteCat X).catAddr wsr p.1 p.2 s false false, false))).map
      (fun e => ((⟨_, _, e⟩ : Σ u v, OExpr (𝐔).signature u v), ([] : List ℕ))) = _ at h
  rw [h1, h2] at h
  cases hE : (𝐗).table (concreteCat X).crossLabel [colourAt X (routeTyping X) s false]
      [colourAt X (routeTyping X) s false] with
  | none => rw [hE] at h; cases h
  | some e =>
      rw [hE] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact PlusSnakeShape.idOnly _ (idOnly_readDropK_table_nil X (routeTyping X) (concExtra X) s _ hE _
        (colF_colourAt s false))

/-- At a port of the empty string, the table of the crossing of the colour of a side with the port has an entry when
the crossing expands. -/
theorem exists_table_of_crossProgram (s : Bool) {p : ℕ × Bool} (hp : p.1 < (concreteCat X).n1 wsr)
    (hw : portWordAt (𝐖) p = []) {E : Σ u v, OExpr (𝐔).signature u v} {ps : List ℕ}
    (h : CExpr.expandVars (𝐗) (𝐖) ((concreteCat X).crossProgram wsr s false p) = some (E, ps)) :
    ∃ e, (𝐗).table (concreteCat X).crossLabel [colourAt X (routeTyping X) s false]
      [colourAt X (routeTyping X) s false] = some e := by
  have hwn : (𝐖).word ((concreteCat X).portNode wsr p.1 p.2) = [] :=
    (word_portNode (Cat := concreteCat X) (ws := wsr) (q := p.1) (hq := hp) (b := p.2)).trans hw
  have h1 : portWordAt (𝐖) ((concreteCat X).catAddr wsr p.1 p.2 s false true, false) =
      [colourAt X (routeTyping X) s false] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (concreteCat X).word_catAddr wsr _ hp, hwn]
    rfl
  have h2 : portWordAt (𝐖) ((concreteCat X).catAddr wsr p.1 p.2 s false false, false) =
      [colourAt X (routeTyping X) s false] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (concreteCat X).word_catAddr wsr _ hp, hwn]
    rfl
  change ((𝐗).table (concreteCat X).crossLabel
    (portWordAt (𝐖) ((concreteCat X).catAddr wsr p.1 p.2 s false true, false))
    (portWordAt (𝐖) ((concreteCat X).catAddr wsr p.1 p.2 s false false, false))).map
      (fun e => ((⟨_, _, e⟩ : Σ u v, OExpr (𝐔).signature u v), ([] : List ℕ))) = _ at h
  rw [h1, h2] at h
  cases hE : (𝐗).table (concreteCat X).crossLabel [colourAt X (routeTyping X) s false]
      [colourAt X (routeTyping X) s false] with
  | none => rw [hE] at h; cases h
  | some e => exact ⟨e, rfl⟩


/-- Readers replaced in the colour passing a string from its right keep it an expression of identities when they do
its crossing. -/
theorem idOnly_readDropK_crossLeftXW (P : Fin (𝐔).letters → Bool) {Y : List (Fin (𝐔).letters)}
    {c c₁ : Fin (𝐔).letters} (E : OExpr (𝐔).signature (Y ++ [c]) ([c₁] ++ Y))
    (hE : Expr.IdOnly (readDropK P E)) : Expr.IdOnly (readDropK P (crossLeftXW E)) := by
  refine ⟨⟨trivial, hE⟩, ?_⟩
  rw [readDropK_castSource]
  exact idOnly_castSource' _ _ ⟨trivial, trivial⟩

set_option maxHeartbeats 4000000 in
/-- **The dual colour of a side passing the empty string, its colour readers replaced, is a colour snake**, when the
crossing of the colour with the empty string becomes an expression of identities. -/
theorem nilSnake_crossDualXW (s : Bool)
    (Lx : OExpr (𝐔).signature ([] ++ ([] ++ [𝐥𝐨 (colourAt X (routeTyping X) s false)]))
      ([𝐥𝐨 (colourAt X (routeTyping X) s false)] ++ []))
    (hL : Expr.IdOnly (readDropK (𝐏𝐜) Lx)) :
    PlusSnakeShape X (routeTyping X) (concExtra X) (readDropK (𝐏𝐜)
      (crossDualXW (c'₀ := 𝐥𝐨 (colourAt X (routeTyping X) s true)) (c'₁ := 𝐥𝐨 (colourAt X (routeTyping X) s true))
        (plusRC X (routeTyping X) (concExtra X) (colourAt X (routeTyping X) s false)) Lx
        (plusRK X (routeTyping X) (concExtra X) (colourAt X (routeTyping X) s false)))) := by
  have hcA : readDropK (𝐏𝐜) (plusRC X (routeTyping X) (concExtra X) (colourAt X (routeTyping X) s false)) =
      dropReads (fun _ => true) (plusRC X (routeTyping X) (concExtra X) (colourAt X (routeTyping X) s false)) := by
    refine readDropK_eq_dropReads_true _ _ ?_
    rw [readLettersOf_plusRC]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact colF_colourAt s false
    · exact colF_colourAt s true
  have hkA : readDropK (𝐏𝐜) (plusRK X (routeTyping X) (concExtra X) (colourAt X (routeTyping X) s false)) =
      dropReads (fun _ => true) (plusRK X (routeTyping X) (concExtra X) (colourAt X (routeTyping X) s false)) := by
    refine readDropK_eq_dropReads_true _ _ ?_
    rw [readLettersOf_plusRK]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact colF_colourAt s true
    · exact colF_colourAt s false
  have key := PlusSnakeShape.snake (X := X) (R := routeTyping X) (ex := concExtra X) s (readDropK (𝐏𝐜) Lx)
    (idOnly_dropReads _ _ hL)
  have heq : readDropK (𝐏𝐜) (crossDualXW (c'₀ := 𝐥𝐨 (colourAt X (routeTyping X) s true))
      (c'₁ := 𝐥𝐨 (colourAt X (routeTyping X) s true))
      (plusRC X (routeTyping X) (concExtra X) (colourAt X (routeTyping X) s false)) Lx
      (plusRK X (routeTyping X) (concExtra X) (colourAt X (routeTyping X) s false))) =
    dropReads (fun _ => true) (crossDualXW (c'₀ := 𝐥𝐨 (colourAt X (routeTyping X) s true))
      (c'₁ := 𝐥𝐨 (colourAt X (routeTyping X) s true))
      (plusRC X (routeTyping X) (concExtra X) (colourAt X (routeTyping X) s false)) (readDropK (𝐏𝐜) Lx)
      (plusRK X (routeTyping X) (concExtra X) (colourAt X (routeTyping X) s false))) := by
    erw [readDropK_crossDualXW, dropReads_true_crossDualXW, hcA, hkA, dropReads_of_idOnly (fun _ => true) _ hL]
    rfl
  exact heq ▸ key

set_option maxHeartbeats 4000000 in
/-- **The dual colour of a side passing a port of the empty string, its colour readers replaced, is a colour snake.** -/
theorem nilOK_crossDualExpr (s : Bool) {p : ℕ × Bool} (hp : p.1 < (concreteCat X).n1 wsr)
    (hw : portWordAt (𝐖) p = []) : NilOK X wsr (crossDualExpr (concreteCat X) wsr s [p]) := by
  intro E ps h
  -- the table entry of the crossing, from the expansion
  obtain ⟨_, _, _, _, _, _, _, -, h2, -, -⟩ := expandVars_comp_inv h
  obtain ⟨_, _, _, _, _, _, _, h3, -, -, -⟩ := expandVars_comp_inv h2
  obtain ⟨_, _, _, _, _, _, _, _, -, h4, -, -⟩ := expandVars_tensor_inv h3
  obtain ⟨_, _, _, _, _, _, _, _, h5, -, -, -⟩ := expandVars_tensor_inv h4
  change CExpr.expandVars (𝐗) (𝐖) (.comp (.tensor ((concreteCat X).idPorts wsr [])
    ((concreteCat X).crossProgram wsr s false p)) (.tensor ((concreteCat X).crossLeftRev wsr s false [])
      (.identity p))) = _ at h5
  obtain ⟨_, _, _, _, _, _, _, h6, -, -, -⟩ := expandVars_comp_inv h5
  obtain ⟨_, _, _, _, _, _, _, _, -, h7, -, -⟩ := expandVars_tensor_inv h6
  obtain ⟨e, hE⟩ := exists_table_of_crossProgram s hp hw h7
  -- the expansion of the dual colour
  have hX := expandVars_crossLeft_word (concreteCat X) wsr (𝐗) s false hp hw (E := e) hE
  have hD := expandVars_crossDualExpr_word (concreteCat X) wsr (𝐗) s hw
    (plusX_cup_eq X (routeTyping X) (concExtra X) (colourAt X (routeTyping X) s false)) hX
    (plusX_cap_eq X (routeTyping X) (concExtra X) (colourAt X (routeTyping X) s false))
  obtain ⟨hE1, -⟩ := Prod.mk.inj (Option.some.inj (hD.symm.trans h))
  subst hE1
  exact nilSnake_crossDualXW s _ (idOnly_readDropK_crossLeftXW _ _ (idOnly_readDropK_casts _ _ _ _
    (idOnly_readDropK_table_nil X (routeTyping X) (concExtra X) s _ hE _ (colF_colourAt s false))))

/-- The bent crossing of the colour of a side with a port of the empty string. -/
theorem nilOK_crossPinv (s : Bool) {p : ℕ × Bool} (hp : p.1 < (concreteCat X).n1 wsr)
    (hw : portWordAt (𝐖) p = []) : NilOK X wsr ((concreteCat X).crossPinv wsr s false p) := by
  have hwd : portWordAt (𝐖) (p.1, !p.2) = [] := by rw [portWordAt_flip, hw]; rfl
  unfold PlusCatalogue.crossPinv
  exact nilOK_comp (nilOK_tensor (nilOK_cup hw) (nilOK_tensor (nilOK_identity _) (nilOK_identity _)))
    (nilOK_comp (nilOK_tensor (nilOK_identity _) (nilOK_tensor (nilOK_crossProgram s hp hwd) (nilOK_identity _)))
      (nilOK_tensor (nilOK_identity _) (nilOK_tensor (nilOK_identity _) (nilOK_cap hw))))

/-- The colour of a side passing a port of the empty string. -/
theorem nilOK_crossRight (s : Bool) {p : ℕ × Bool} (hp : p.1 < (concreteCat X).n1 wsr)
    (hw : portWordAt (𝐖) p = []) : NilOK X wsr ((concreteCat X).crossRight wsr s false [p]) := by
  unfold PlusCatalogue.crossRight PlusCatalogue.crossRight1 PlusCatalogue.crossRight
  exact nilOK_comp (nilOK_tensor (nilOK_crossPinv s hp hw) (nilOK_idPorts [])) (nilOK_tensor (nilOK_identity _)
    (nilOK_identity _))

set_option maxHeartbeats 4000000 in
/-- **The crossings of a string crossing the branch, at a port of the empty string.** -/
theorem nilOK_chiTerm (s : Bool) {p : ℕ × Bool} (hp : p.1 < (concreteCat X).n1 wsr)
    (hw : portWordAt (𝐖) p = []) : NilOK X wsr (flatten (concreteCat X) wsr (chiTerm (concreteCat X) wsr s [p])) := by
  simp only [chiTerm, flatten, Section14Composite.crossPiece, crossDualPiece]
  exact nilOK_comp (nilOK_tensor (nilOK_idPorts _) (nilOK_crossRight s hp hw))
    (nilOK_comp (nilOK_tensor (nilOK_idPorts _) (nilOK_tensor (nilOK_crossRight s hp hw) (nilOK_idPorts _)))
      (nilOK_tensor (nilOK_crossDualExpr s hp hw) (nilOK_idPorts _)))

set_option maxHeartbeats 4000000 in
/-- The crossings of the colour wires of one side of a rotation with a port of the empty string. -/
theorem nilOK_sideChi {p : ℕ × Bool} (hw : portWordAt (𝐖) p = []) :
    ∀ o, (o ≠ none → p.1 < (concreteCat X).n1 wsr) →
      NilOK X wsr (flatten (concreteCat X) wsr (sideChi (concreteCat X) wsr p o))
  | none, _ => by simp only [sideChi, flatten]; exact nilOK_idPorts _
  | some sp, hp => by
    simp only [sideChi, flatten, Section14Composite.crossPiece, crossDualPiece]
    exact nilOK_comp (nilOK_tensor (nilOK_idPorts _) (nilOK_crossRight sp.side (hp (by simp)) hw))
      (nilOK_tensor (nilOK_crossDualExpr sp.side (hp (by simp)) hw) (nilOK_idPorts _))

set_option maxHeartbeats 4000000 in
/-- **The crossings of a wrap of a rotation, at a port of the empty string.** -/
theorem nilOK_rotChi (oR oL : Option (RotSide (plusDataKit X (routeBlocks X) (routeBanks X)))) {p : ℕ × Bool}
    (hp : (oR ≠ none ∨ oL ≠ none) → p.1 < (concreteCat X).n1 wsr) (hw : portWordAt (𝐖) p = []) :
    NilOK X wsr (flatten (concreteCat X) wsr (rotChi (concreteCat X) wsr oR oL p)) := by
  simp only [rotChi, flatten]
  exact nilOK_comp (nilOK_tensor (nilOK_idPorts _) (nilOK_sideChi hw oL (fun h => hp (Or.inr h))))
    (nilOK_tensor (nilOK_sideChi hw oR (fun h => hp (Or.inl h))) (nilOK_idPorts _))

/-- **The ports of the crossings of a crossing wrap are nodes of the program**: every port `q` of which `χ` is the
crossings of a string crossing the branch, or of a wrap of a rotation with a side that is not the identity, has its
address among the nodes before the duals. -/
def CrossChiPortsBelow (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) :
    Prop :=
  ∀ q : ℕ × Bool, ((∃ s, chi = chiTerm (concreteCat X) wsr s [q]) ∨
    ∃ oR oL, chi = rotChi (concreteCat X) wsr oR oL q ∧ (oR ≠ none ∨ oL ≠ none)) → q.1 < (concreteCat X).n1 wsr

set_option maxHeartbeats 4000000 in
/-- **The crossings of a crossing wrap by the empty string, their colour readers replaced, are assembled from
identities and colour snakes** (Lemma 14.51 with no letter). -/
theorem nilOK_flatten_of_shape {p : Word}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hshape : PlusCrossChiShape (concreteCat X) wsr p chi []) (hq : CrossChiPortsBelow (X := X) (wsr := wsr) chi) :
    NilOK X wsr (flatten (concreteCat X) wsr chi) := by
  rcases hshape with ⟨s, q, -, rfl, hY⟩ | ⟨oR, oL, q, -, rfl, hY⟩
  · have hw : portWordAt (𝐖) q = [] := (pws_single q).symm.trans hY
    exact nilOK_chiTerm s (hq q (Or.inl ⟨s, rfl⟩)) hw
  · have hw : portWordAt (𝐖) q = [] := (pws_single q).symm.trans hY
    exact nilOK_rotChi oR oL (fun h => hq q (Or.inr ⟨oR, oL, rfl, h⟩)) hw

end Nil

end SymPlGH.Paper.Section14Record
