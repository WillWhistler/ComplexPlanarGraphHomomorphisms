module

public import SymPlGH.Paper.Section14PlusKeyDisc
public import SymPlGH.Paper.Section14PlusExpandAt
public import SymPlGH.Paper.Section14PlusCapRule
public import SymPlGH.Paper.Section14PlusFoldEnvStations
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC1Plus
public import SymPlGH.Paper.Section14DiscHiddenTurns

/-!
# The facts of the discs of the keys of the list of the fold (proof of Lemma 14.36)

A key of the list of the fold is a disc `δ` of the pruned family of the root disc `Δ`, its position `p` and a station
`(ρ, c)` among the reached pairs at the right offset of `p` (`plusStations`). At a closed text whose closed expression
is the expansion of the term of `Δ`, the structural hypotheses of the facts of the disc of the key
(`plusKeyDisc_facts`) hold:

* the station is reached at its lift, and its lift is the right offset of the position (`plusStations`);
* the right offset of the position is the right lift of the disc standing at it (Lemma 13.17, Lemma 14.43): a
  juxtaposition `f ⊗ g` contributes, at its left arm, the left lift past the target of `g`, and the target of the
  expansion of `g` is the target of `g` read in the letters (`discAt_leftLift_pathOffset`);
* the port of the expansion is the port of the disc read in the letters, so a bound on the ports of the family bounds
  it (`plusKey_port_le`);
* the front of the expansion is the front of the disc read in the letters; the front of every disc of the list has old
  letters (Section 14.10), whose typed letters are lines at every lift (`plusKey_lines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

/-! ## The right offset of a position, one step at a time -/

section Offset

variable {H : Type} [Group H]

/-- **The right offset one step further up**: the offset of `st :: p` is the offset of `p` in the arm of the step,
followed by the lift of the step itself. -/
theorem pathOffset_cons (f : List Step → H) (st : Step) (p : List Step) :
    pathOffset f (st :: p) = pathOffset (fun q => f (st :: q)) p * f [st] := by
  unfold pathOffset
  rw [List.length_cons, List.range_succ_eq_map, List.reverse_cons, List.map_append, List.prod_append]
  simp only [List.map_reverse, List.map_map, Function.comp_def, List.take_succ_cons, List.take_zero,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- **The right offset reads only nonempty prefixes.** -/
theorem pathOffset_congr {f g : List Step → H} (h : ∀ q, q ≠ [] → f q = g q) (p : List Step) :
    pathOffset f p = pathOffset g p := by
  unfold pathOffset
  congr 1
  refine List.map_congr_left fun k hk => h _ ?_
  rw [List.mem_reverse, List.mem_range] at hk
  rw [Ne, List.take_eq_nil_iff]
  rintro (h0 | h0)
  · omega
  · subst h0; simp at hk

end Offset

/-! ## The lifts of the steps of a term, one step at a time -/

section StepLift

variable {W A : Type} (K : Kinds W A) {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) (idx : W → Fin n)

theorem term_sub_cons {t t₁ : Term W A} {st : Step} (hs : t.sub [st] = some t₁) (rest : List Step) :
    t.sub (st :: rest) = t₁.sub rest := by
  cases t <;> cases st <;> simp only [Term.sub, reduceCtorEq, Option.some.injEq] at hs ⊢ <;> subst hs <;> rfl

/-- **The lift of a step below the first one is the lift of the step in the arm of the first one.** -/
theorem termStepLift_cons {t t₁ : Term W A} {st : Step} (hs : t.sub [st] = some t₁) {q : List Step} (hq : q ≠ []) :
    termStepLift K σ idx t (st :: q) = termStepLift K σ idx t₁ q := by
  obtain ⟨a, q', rfl⟩ := List.exists_cons_of_ne_nil hq
  unfold termStepLift
  rw [List.getLast?_cons_cons, List.dropLast_cons_cons, List.cons_append, term_sub_cons hs]

/-- **The right offset in a composite or a juxtaposition**, one step down: the offset in the arm, followed by the lift of
the step. -/
theorem pathOffset_termStepLift_cons {t t₁ : Term W A} {st : Step} (hs : t.sub [st] = some t₁) (p : List Step) :
    pathOffset (termStepLift K σ idx t) (st :: p) =
      pathOffset (termStepLift K σ idx t₁) p * termStepLift K σ idx t [st] := by
  rw [pathOffset_cons]
  congr 1
  exact pathOffset_congr (fun q hq => termStepLift_cons K σ idx hs hq) p

theorem termStepLift_single_ne_tens_l (t : Term W A) {st : Step} (hst : st ≠ Step.tens_l) :
    termStepLift K σ idx t [st] = 1 := by
  cases st <;> first | exact absurd rfl hst | rfl

end StepLift

/-! ## The right lift of a disc is the right offset of its position -/

section Lift

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ} {H : Type} [Group H]
  (σ : Fin P.R.letters → H) {G Z : Type} {readers : Fin P.R.letters → ℕ}

/-- The target of the expansion of a typed term whose parts denote values is its target read in the letters. -/
theorem expandVars_tgt_eq (h : PieceHyps Cat ws dimE) {t : Term Letter (Section14Composite.Piece P)} (hd : PartsDen Cat ws t)
    (ht : t.Typed (plusKinds Cat ws)) {u v : List (Fin P.R.letters)} {e : OExpr P.R.signature u v} {ps : List ℕ}
    (he : CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws t) = some (⟨u, v, e⟩, ps)) :
    u = (t.src (plusKinds Cat ws)).map P.X.letterOf ∧ v = (t.tgt (plusKinds Cat ws)).map P.X.letterOf := by
  obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_parts h hd ht rfl rfl
  have hx := Option.some.inj (he.symm.trans h₀)
  exact ⟨congrArg (fun x => x.1.1) hx, congrArg (fun x => x.1.2.1) hx⟩

/-- **The exterior word of a position of an expression**: the targets of the right arms of the juxtapositions passed
on the way down, innermost first; none when the position does not exist. -/
def exprPathW {n : ℕ} {S : CouponSignature n} : {u v : List (Fin n)} → Expr S u v → List Step → Option (List (Fin n))
  | _, _, _, [] => some []
  | _, _, Evaluation.Odd.Record.Expr.comp f _, Step.compL :: p => exprPathW f p
  | _, _, Evaluation.Odd.Record.Expr.comp _ g, Step.compR :: p => exprPathW g p
  | _, _, @Evaluation.Odd.Record.Expr.tensor _ _ _ _ _ v₂ f _, Step.tens_l :: p => (exprPathW f p).map (· ++ v₂)
  | _, _, Evaluation.Odd.Record.Expr.tensor _ g, Step.tens_r :: p => exprPathW g p
  | _, _, _, _ :: _ => none

/-- The exterior word of a disc standing at a position is the exterior word of the position. -/
theorem DiscAt.exprPathW_eq {n : ℕ} {S : CouponSignature n} {H' : Type} [Group H'] {σ' : Fin n → H'}
    {readers' : Fin n → ℕ} {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab' : Z → Expr.Labels G readers' e'}
    {r r' : H'} {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers' e} {p : List Step}
    {W : List (Fin n)} {o : ℕ} (hD : DiscAt σ' e' lab' r e lab p W o r') : exprPathW e p = some W := by
  induction hD with
  | here r => cases e' <;> rfl
  | compL _ ih => exact ih
  | compR _ ih => exact ih
  | tensL _ ih => simp only [exprPathW, ih, Option.map_some]
  | tensR _ ih => exact ih

/-- **The right offset of a position is the left lift past its exterior word** (Lemma 13.17, Lemma 14.43): when a typed
term `t` whose parts denote values expands to `e`, the left lift past the exterior word of a position `p` of `t` in `e`
is the right offset of `p` (the lifts of the steps of `t` along `p`). -/
theorem exprPathW_leftLift_pathOffset (h : PieceHyps Cat ws dimE) :
    ∀ (p : List Step) (t t' : Term Letter (Section14Composite.Piece P)), t.sub p = some t' → PartsDen Cat ws t →
      t.Typed (plusKinds Cat ws) → ∀ (r : H) {u v : List (Fin P.R.letters)} (e : OExpr P.R.signature u v)
      (ps : List ℕ), CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws t) = some (⟨u, v, e⟩, ps) →
      ∀ W : List (Fin P.R.letters), exprPathW e p = some W →
        leftLift σ W r = pathOffset (termStepLift (plusKinds Cat ws) σ P.X.letterOf t) p * r
  | [], t, t', _, _, _, r, u, v, e, ps, _, W, hW => by
      simp only [exprPathW, Option.some.injEq] at hW
      subst hW
      simp
  | Step.compL :: p, .comp f g, t', hs, hd, ht, r, u, v, e, ps, he, W, hW => by
      obtain ⟨u₀, v₀, w₀, e₁, e₂, pf, pg, hf, -, hE, -⟩ := expandVars_comp_inv he
      cases hE
      rw [exprPathW_leftLift_pathOffset h p f t' hs (partsDen_comp_iff.mp hd).1 ht.1 r e₁ pf hf W hW,
        pathOffset_termStepLift_cons _ σ _ (t₁ := f) (by simp [Term.sub]),
        termStepLift_single_ne_tens_l _ σ _ _ (by decide), mul_one]
  | Step.compR :: p, .comp f g, t', hs, hd, ht, r, u, v, e, ps, he, W, hW => by
      obtain ⟨u₀, v₀, w₀, e₁, e₂, pf, pg, -, hg, hE, -⟩ := expandVars_comp_inv he
      cases hE
      rw [exprPathW_leftLift_pathOffset h p g t' hs (partsDen_comp_iff.mp hd).2 ht.2.1 r e₂ pg hg W hW,
        pathOffset_termStepLift_cons _ σ _ (t₁ := g) (by simp [Term.sub]),
        termStepLift_single_ne_tens_l _ σ _ _ (by decide), mul_one]
  | Step.tens_l :: p, .tensor f g, t', hs, hd, ht, r, u, v, e, ps, he, W, hW => by
      obtain ⟨u₀, v₀, u₂, v₂, e₁, e₂, pf, pg, hf, hg, hE, -⟩ := expandVars_tensor_inv he
      cases hE
      simp only [exprPathW] at hW
      obtain ⟨W', hW', rfl⟩ := Option.map_eq_some_iff.mp hW
      have hv₂ := (expandVars_tgt_eq h (partsDen_tensor_iff.mp hd).2 ht.2 hg).2
      have hl := termStepLift_tens_l (plusKinds Cat ws) σ P.X.letterOf (Term.tensor f g) [] (g := g)
        (by simp [Term.sub]) r
      rw [List.nil_append, ← hv₂] at hl
      rw [leftLift_append, exprPathW_leftLift_pathOffset h p f t' hs (partsDen_tensor_iff.mp hd).1 ht.1 _ e₁ pf hf
        W' hW', pathOffset_termStepLift_cons _ σ _ (t₁ := f) (by simp [Term.sub]), mul_assoc, hl]
  | Step.tens_r :: p, .tensor f g, t', hs, hd, ht, r, u, v, e, ps, he, W, hW => by
      obtain ⟨u₀, v₀, u₂, v₂, e₁, e₂, pf, pg, -, hg, hE, -⟩ := expandVars_tensor_inv he
      cases hE
      rw [exprPathW_leftLift_pathOffset h p g t' hs (partsDen_tensor_iff.mp hd).2 ht.2 r e₂ pg hg W hW,
        pathOffset_termStepLift_cons _ σ _ (t₁ := g) (by simp [Term.sub]),
        termStepLift_single_ne_tens_l _ σ _ _ (by decide), mul_one]
  | Step.compL :: _, .atom _, _, hs, _, _, _, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.compR :: _, .atom _, _, hs, _, _, _, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.tens_l :: _, .atom _, _, hs, _, _, _, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.tens_r :: _, .atom _, _, hs, _, _, _, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.compL :: _, .ident _, _, hs, _, _, _, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.compR :: _, .ident _, _, hs, _, _, _, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.tens_l :: _, .ident _, _, hs, _, _, _, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.tens_r :: _, .ident _, _, hs, _, _, _, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.tens_l :: _, .comp _ _, _, hs, _, _, _, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.tens_r :: _, .comp _ _, _, hs, _, _, _, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.compL :: _, .tensor _ _, _, hs, _, _, _, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.compR :: _, .tensor _ _, _, hs, _, _, _, _, _, _, _, _, _, _ => by simp [Term.sub] at hs

/-- **The right lift of a disc is the right offset of its position** (Lemma 13.17, Lemma 14.43): when a typed term `t`
whose parts denote values expands to `e`, the right lift `leftLift σ W r` of a labelled subexpression standing in `e`
at a position `p` of `t` is the right offset of `p` times `r`. -/
theorem discAt_leftLift_pathOffset (h : PieceHyps Cat ws dimE) {p : List Step} {t t' : Term Letter (Section14Composite.Piece P)}
    (hs : t.sub p = some t') (hd : PartsDen Cat ws t) (ht : t.Typed (plusKinds Cat ws)) (r : H)
    {u v : List (Fin P.R.letters)} {e : OExpr P.R.signature u v} {ps : List ℕ} {lab : Z → Expr.Labels G readers e}
    (he : CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws t) = some (⟨u, v, e⟩, ps))
    {u' v' : List (Fin P.R.letters)} {e' : OExpr P.R.signature u' v'} {lab' : Z → Expr.Labels G readers e'}
    {W : List (Fin P.R.letters)} {o : ℕ} {r' : H} (hD : DiscAt σ e' lab' r e lab p W o r') :
    leftLift σ W r = pathOffset (termStepLift (plusKinds Cat ws) σ P.X.letterOf t) p * r :=
  exprPathW_leftLift_pathOffset σ h p t t' hs hd ht r e ps he W hD.exprPathW_eq

end Lift

/-! ## The selected word of a front of old letters -/

section SelWord

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- Every letter of the selected word of a selected word at a lift is the typed letter of one of its letters at some
lift. -/
theorem mem_selWord_lo : ∀ (tw : TSel readers) (l : H), ∀ y ∈ T.selWord readers hreaders tw l,
    ∃ (l' : H) (a : Fin n), a ∈ tw.letters ∧ y.1 = T.lo l' a
  | [], _, y, hy => by simp [LiftedLetters.selWord] at hy
  | ⟨a, i⟩ :: rest, l, y, hy => by
      simp only [LiftedLetters.selWord, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨l, a, List.mem_cons_self .., rfl⟩
      · obtain ⟨l', b, hb, e⟩ := mem_selWord_lo rest _ y hy
        exact ⟨l', b, List.mem_cons_of_mem _ hb, e⟩

end SelWord

/-! ## The keys of the list of the fold -/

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
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

/-- **The lifts of the steps of the term of the root** (the right offsets of Lemma 14.44): the lift of a step at the
left factor of a juxtaposition is the inverse of the permutation of the target of the right factor. -/
abbrev plusRootStepLift (r₀ : Record) (tR : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) :
    List Step → Equiv.Perm 𝐕 :=
  termStepLift (𝐊 r₀) (𝐓𝐋𝐔).σ (plusX X (routeTyping X) (concExtra X)).letterOf tR

/-- **The station of a key of the list of the fold is reached at its lift, and its lift is the right offset of its
position.** -/
theorem plusKey_reached_offset {W A : Type} (stepLift : List Step → Equiv.Perm 𝐕) {Δ : Disc W A}
    {leaf : Disc W A → Bool} {k : Disc W A × List Step × (Equiv.Perm 𝐕 × Fin (𝐌).blocks)}
    (hk : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) stepLift)) :
    (𝐓𝐋𝐔).Reached (𝐌) k.2.2.1 k.2.2.2 ∧ k.2.2.1 = pathOffset stepLift k.2.1 := by
  obtain ⟨δ, p, ω⟩ := k
  have h := (mem_plusDiscList.mp hk).2
  unfold plusStations at h
  rw [mem_reachedAt] at h
  exact ⟨h.2, h.1⟩

set_option maxHeartbeats 4000000 in
/-- **The lift of a key is the right lift of its disc** (Lemma 13.17, Lemma 14.43): when the closed expression of the
text is the expansion of a typed term `tR` whose parts denote values, the disc of the key is the part of `tR` at its
position, and the lift of the key is the right offset of the position, then the lift of the key is the right lift
`leftLift σ W 1` of every disc standing at the position of the key. -/
theorem plusKey_lift_eq {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    {tR : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program tR) = some (⟨[], [], t.E⟩, t.ps))
    (hd : PartsDen (concreteCat X) r₀.program tR) (ht : tR.Typed (𝐊 r₀))
    (hsub : tR.sub k.2.1 = some (k.1.term (𝐊 r₀))) (hk : k.2.2.1 = pathOffset (plusRootStepLift X r₀ tR) k.2.1) :
    ∀ d : PlusDiscAtData X r₀ t, d.Valid hidt k → k.2.2.1 = leftLift (𝐓𝐋𝐔).σ d.W 1 := by
  intro d hdv
  have e := discAt_leftLift_pathOffset (𝐓𝐋𝐔).σ h hsub hd ht 1 hR hdv.2
  rw [mul_one] at e
  rw [hk]
  exact e.symm

set_option maxHeartbeats 4000000 in
/-- **The port and the front of the expansion at a key** are those of its disc read in the letters. -/
theorem plusKey_port_front {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀)) (d : PlusDiscAtData X r₀ t) (hdv : d.Valid hidt k) :
    d.u = k.1.port.map (plusX X (routeTyping X) (concExtra X)).letterOf ∧
      d.v = (k.1.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf := by
  obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h hdk hv
  have hx := Option.some.inj (hdv.1.symm.trans h₀)
  exact ⟨congrArg (fun x => x.1.1) hx, congrArg (fun x => x.1.2.1) hx⟩

set_option maxHeartbeats 4000000 in
/-- **The port of the expansion at a key is bounded** by a bound of the port of its disc. -/
theorem plusKey_port_le {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))
    (hv : k.1.Valid (𝐊 r₀)) {N : ℕ} (hN : k.1.port.length ≤ N) :
    ∀ d : PlusDiscAtData X r₀ t, d.Valid hidt k → d.u.length ≤ N := by
  intro d hdv
  rw [(plusKey_port_front X hidt h hdk hv d hdv).1, List.length_map]
  exact hN

set_option maxHeartbeats 4000000 in
/-- **The letters of the front of the expansion at a key are lines** (Section 14.10, Lemma 14.50): when the front of
its disc has old letters, the letters of the selected word of the expansion at the numbers of the key, at any lift,
are typed letters of old letters, lines at every lift. -/
theorem plusKey_lines {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    (hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) (fr : PlusDiscKey X → ℕ → ∀ a, Fin ((𝐫𝐝) a))
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) (hv : k.1.Valid (𝐊 r₀))
    (hold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames) :
    ∀ d : PlusDiscAtData X r₀ t, d.Valid hidt k → ∀ (l : Equiv.Perm 𝐕),
      ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (frontOfNums d.v (fr k)) l, (𝐌).isLine y.1 := by
  intro d hdv l y hy
  obtain ⟨l', a, ha, hya⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ l y hy
  rw [frontOfNums_letters, (plusKey_port_front X hidt h hdk hv d hdv).2] at ha
  rw [hya]
  exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l' a
    (plus_front_numbered X (routeTyping X) (concExtra X) (concreteCat X) (fun m hm => hm) hold a ha)

/-! ## The facts of the discs of the keys of the list of the fold -/

/-- **The names of the runs at the hidden readers of a closed text**: the codes read from the turns of the chains
(Lemma 14.55 (b)). -/
abbrev plusRouteHid (r₀ : Record) (t : PlusClosedText X Cp r₀) : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃) :=
  plusHiddenName (runWs X Cp r₀) t.hE (plusDiscTurns (runWs X Cp r₀) t.hE)

set_option maxHeartbeats 4000000 in
/-- **The codes read from the turns of the chains name the runs** at every closed text (Lemmas 14.23, 14.47, 14.55). -/
theorem plusRouteHid_named {words : List GroupWordNode} (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s))) :
    PlusHiddenNamed (runWs X Cp r₀) t.hE words dflt (plusRouteHid X r₀ t) :=
  plusHiddenNamed_route

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold** (Lemma 14.36, with Lemmas 13.17, 14.43, 14.50,
14.55): let `Δ` be the disc of a node `i` of the record, with a front of old letters, whose term expands to the closed
expression of the text, with parts denoting values, and let the ports of the discs of its family have at most `N`
letters. Then at every key of the list of the discs of the pruned family of `Δ`, with the stations at the right
offsets of the steps of the term of `Δ`, the disc of the key (at the names of the runs read from the turns) has the
facts at `N`. -/
theorem plusKeyDisc_facts_of_list {words : List GroupWordNode}
    (fr : PlusDiscKey X → ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
      (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
        Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
          ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))
    (r₀ : Record) (t : PlusClosedText X Cp r₀) {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) {kit : RecordKit}
    {i : ℕ} (hi : i < r₀.exprs.length) (hwt : r₀.WellTyped kit) (hwo : (concreteCat X).WiresOld)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : (Record.partsAt (concreteCat X) leg kit r₀ i).disc = some Δ) (hv : Δ.Valid (𝐊 r₀))
    (hf : ∀ a ∈ Δ.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))))) :
    (∃ d : PlusDiscAtData X r₀ t, d.Valid (plusRouteHid X r₀ t) k) ∧
      (plusKeyDisc X (plusRouteHid X) fr dfl r₀ t k (words := words)).Facts N := by
  obtain ⟨δ, p, ω⟩ := k
  have hfam := mem_family_of_mem_plusDiscList hk
  obtain ⟨hsub, hvδ⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  obtain ⟨hold, -, -⟩ := partsAt_plusDiscList_old (concreteCat X) leg hwo hwt hi hΔ hv hf hk
  obtain ⟨hreach, hoff⟩ := plusKey_reached_offset X _ hk
  have hdδ := partsDen_at_sub hdΔ hsub
  have hex := plusDiscAtData_exists X r₀ t (δ, p, ω) (plusRouteHid X r₀ t) (Δ.term (𝐊 r₀)) hR hsub
  refine ⟨hex, plusKeyDisc_facts X (plusRouteHid X) fr dfl r₀ t (δ, p, ω) hex N
    (plusRouteHid_named X r₀ t (dfl r₀ t)) hreach
    (plusKey_lift_eq X (plusRouteHid X r₀ t) h hR hdΔ (Disc.term_typed (𝐊 r₀) Δ hv).1 hsub hoff)
    (plusKey_port_le X (plusRouteHid X r₀ t) h hdδ hvδ (hN _ hfam))
    (fun d hd => plusKey_lines X (plusRouteHid X r₀ t) fr h hdδ hvδ hold d hd _)⟩

end SymPlGH.Paper.Section14Record
