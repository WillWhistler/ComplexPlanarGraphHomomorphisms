module

public import SymPlGH.Paper.Section14PlusCrossReadsAt

/-!
# The readers of the nested read cups of a crossing wrap read the right-end numbers (Lemma 14.36, Lemma 14.47)

At a key whose disc is a crossing wrap `.wrap p Y χ da` by a string of old letters, at a closed text with one label per
run and every turn letter off the colour wires linked to a variable, with the names of the runs (`plusHidOn`) and the
front numbers `frZ` of the key, at every disc standing at the position of the key and a tuple of `Inv`, the readers
of the nested read cups of `Y`, with the readers at the colour turns replaced, read at the letter `k` the number of
its right end, the front number at the place `|Y| + |vd| + (|Y| - 1 - k)` (`plusCrossCupReads_of_disc`).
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

/-- The leaves of the nested cups of a list of ports are their cups, the cup of the port `j` at the leaf `2 j`. -/
theorem leaves_cupPorts_cup {P : PlusData} (Cat : PlusCatalogue P) (wsr : WordProgram) :
    ∀ (ps : List (ℕ × Bool)) (o o' : ℕ) (qq : ℕ × Bool),
      ((o', CExpr.cup qq) ∈ leavesFrom (Cat.cupPorts wsr ps) o →
        ∃ j, j < ps.length ∧ o' = o + 2 * j ∧ ps[j]? = some qq) ∧
      (o', CExpr.cap qq) ∉ leavesFrom (Cat.cupPorts wsr ps) o
  | [], o, o', qq => by simp [PlusCatalogue.cupPorts, leavesFrom]
  | [p], o, o', qq => by
      simp only [PlusCatalogue.cupPorts, leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.cup.injEq,
        reduceCtorEq, and_false, not_false_eq_true, and_true]
      rintro ⟨rfl, rfl⟩
      exact ⟨0, by simp, by simp, rfl⟩
  | p :: p' :: ps, o, o', qq => by
      have ih := leaves_cupPorts_cup Cat wsr (p' :: ps) (o + 2) o' qq
      simp only [PlusCatalogue.cupPorts, leavesFrom, leafCount, List.mem_append, List.mem_singleton, Prod.mk.injEq,
        CExpr.cup.injEq, reduceCtorEq, and_false, false_or, or_false] at ih ⊢
      refine ⟨?_, ?_⟩
      · rintro (⟨rfl, rfl⟩ | h)
        · exact ⟨0, by simp, by simp, rfl⟩
        · obtain ⟨j, hj, rfl, hq⟩ := ih.1 (by simpa [Nat.add_assoc] using h)
          exact ⟨j + 1, by simp at hj ⊢; omega, by omega, by simpa using hq⟩
      · intro h
        exact ih.2 (by simpa [Nat.add_assoc] using h)

/-- The dual of a listed string of letters with listed duals is listed. -/
theorem plusCross_listed_dualWord {Y : Word} (hY : ∀ a ∈ Y, a ∈ (𝐂).letters ∧ dualLetter a ∈ (𝐂).letters) :
    (𝐂).Listed (WordNode.dualWord Y) := by
  intro a ha
  simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact (hY b hb).2

set_option maxHeartbeats 32000000 in
/-- **Every turn reached with no move from the cup of the letter `u` of a crossing wrap at a key reads the front
number of the right end of the letter `u`** (Lemma 14.47, at the closed disc). -/
theorem plusCross_key_name {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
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
    {words : List GroupWordNode} {z : t.Tuple} (hinv : plusInv (le_refl _) (𝐗) ws t.hE words z)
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
    first | rfl | exact ⟨rfl, rfl⟩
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
  have key := plusCross_letter_name X (hE := t.hE) (r₀ := r₀) rfl hone hlink hinv hp (List.cons_ne_nil _ _) hl hld hold
    (np := wP'.length) (nb := up.length) (vd := vd)
    (fun t' => by rw [(length_runSrc_runTgt_offset _ t' 0).2]; exact hTP.2)
    ((length_runSrc _ _ 0).symm.trans ((hTχ 0).1.trans (by rw [List.length_append, hlb])))
    (fun t' => by rw [(hTχ t').2, List.length_append, hlb])
    ((length_runSrc _ _ 0).symm.trans (hTd 0).1) (fun t' => (hTd t').2)
    hF hfk' hu hw hvt hn
  rw [plusRoot_val_turn X hinv hn, key]
  have hgd : (x :: Xs).getD u x = (x :: Xs)[u] := by
    rw [List.getD_eq_getElem _ _ hu]
  rw [hgd]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The colour turns at the cups of a crossing wrap are its readers of colour letters**: at a key whose disc is a
crossing wrap, the coordinates of the colour turns agree at the readers of the expansion `cupE` of the cups of the
string with the colour bit of the letters they read. -/
theorem plusCross_cupE_kindDrops {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) (hws : ws = (concreteCat X).plusProgram r₀.program) {Δ : 𝔻}
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) {k : PlusDiscKey X}
    (hsub : (Δ.term (𝐊 r₀)).sub k.2.1 = some (k.1.term (𝐊 r₀)))
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝔻} (hk : k.1 = .wrap p Y chi da)
    {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} (eP : Expr (𝐔).signature wP wP')
    (cupE : Expr (𝐔).signature [] Cw) (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up))
    (ed : Expr (𝐔).signature up vd) (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    (hC : CExpr.expandVars (𝐗) ws ((concreteCat X).cupPorts r₀.program
      (Section14Composite.leafPorts (concreteCat X) r₀.program Y)) = some (⟨_, _, cupE⟩, []))
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)}
    {labE : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) t.E} {W : List (Fin (𝐔).letters)} {o : ℕ}
    {ρ ρ' : Equiv.Perm (ClassVariant D DL DR C)}
    (hdisc : DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) lab ρ t.E labE k.2.1 W o ρ') :
    KindDrops (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ws c
      (i + (2 + Expr.arity eP) + o)) (colF (concreteCat X)) cupE := by
  intro j a hj
  have hjs := mem_readSlots_of_kindIdx cupE j a hj
  have hjl := lt_arity_of_kindIdx_succ cupE hj
  have hw : j ∈ wordCoords ws (𝐗) (plusWp X (routeTyping X) (concExtra X) ws)
      ((concreteCat X).cupPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program Y)) := by
    rcases plus_readSlots_sub X (routeTyping X) (concExtra X) ws _ hC j hjs with h | h
    · exact h
    · exact absurd h List.not_mem_nil
  subst hws hc
  have hsub' : (Δ.term (𝐊 r₀)).sub (k.2.1 ++ [Step.compL, Step.tens_r]) =
      some (Term.atom ((plusKinds (concreteCat X) r₀.program).cup Y)) := by
    rw [sub_path hsub, hk]
    simp [Disc.term, Term.sub]
  have hcs := compressedSub_flatten (Cat := concreteCat X) (ws := r₀.program) hsub'
  have hroot := wordCoords_shift_sub (𝐗) _ _ hcs t.hE j hw
  have hoff : offAt t.E (k.2.1 ++ [Step.compL, Step.tens_r]) = o + (2 + Expr.arity eP) := by
    rw [(hdisc.offAt_append _).1]
    simp only [wrapYE, offAt, offAt_nil, Expr.arity]
    omega
  rw [hoff] at hroot
  have hlt : j + (2 + Expr.arity eP) < Expr.arity (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) := by
    simp only [Expr.arity]
    omega
  have hk1 := (DiscAt.kindIdx_getD hdisc).2 _ hlt
  have hk2 : (Expr.kindIdx (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)).getD (j + (2 + Expr.arity eP)) 0 =
      (Expr.kindIdx cupE).getD j 0 := by
    rw [show j + (2 + Expr.arity eP) = (j + (1 + Expr.arity eP)) + 1 by omega,
      kindIdx_comp_left _ _ (by simp only [Expr.arity]; omega), kindIdx_tensor_right]
  exact plusColourCoords_eq_colF (Cat := concreteCat X) (r := r₀) (plusCatalogue_lettersApart X _ _)
    (plusCatalogue_wordsListed X _ _ r₀.program) t.hE (j := j + (2 + Expr.arity eP) + o) (a := a)
    (by rw [show j + (2 + Expr.arity eP) + o = o + (2 + Expr.arity eP) + j by omega]; exact hroot)
    (hk1.trans (hk2.trans hj))

/-- The letters of the cup of a leaf port of an old letter are kept. -/
theorem plusCross_nc_leaf (wsr : WordProgram) (y : Letter)
    (hy : y ∈ (concreteCat X).letters ∧ dualLetter y ∈ (concreteCat X).letters)
    (ho : y.1 ∈ (concreteCat X).oldNames) :
    (portWordAt ((concreteCat X).plusProgram wsr) ((concreteCat X).leafAddr wsr y, false) ++
      WordNode.dualWord (portWordAt ((concreteCat X).plusProgram wsr) ((concreteCat X).leafAddr wsr y, false))).all
      (fun a => !(𝐏𝐜) (𝐥𝐨 a)) = true := by
  have hw : portWordAt ((concreteCat X).plusProgram wsr) ((concreteCat X).leafAddr wsr y, false) = [y] := by
    simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) wsr y hy.1]
  rw [hw]
  have h1 := plus_colF_old X hy.1 ho
  have h2 := plus_colF_old X hy.2 (by simpa [dualLetter] using ho)
  simp [WordNode.dualWord, h1]
  simpa [dualLetter] using h2

/-- Readers read given numbers along equal expressions at heterogeneously equal labels. -/
theorem layerReads_of_eq_heq {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {f : ℕ → ℕ}
    {u v : List (Fin n)} {e e' : Expr S u v} (he : e = e') {ℓ : Expr.Labels G readers e}
    {ℓ' : Expr.Labels G readers e'} (hl : HEq ℓ ℓ') (h : LayerReads f e ℓ) : LayerReads f e' ℓ' := by
  subst he
  cases hl
  exact h

set_option maxHeartbeats 32000000 in
/-- **The readers of the nested read cups of a crossing wrap read the right-end numbers** (Lemma 14.36, Lemma 14.47):
at a key whose disc is a crossing wrap `.wrap p (x :: Xs) χ da` by a string of old letters, at a closed text with one
label per run and every turn letter off the colour wires linked to a variable, with the names of the runs and the
front numbers `frZ` of the key at its front variables, at every disc standing at the position of the key and a tuple
of `Inv`, with the readers at the colour turns replaced, the readers of the read cup of the letter `k` read the number
of the right end of the letter `k`, at the front place `|x :: Xs| + |vd| + (|x :: Xs| - 1 - k)`. -/
theorem plusCrossCupReads_of_disc {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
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
    {words : List GroupWordNode} {z : t.Tuple} (hinv : plusInv (le_refl _) (𝐗) ws t.hE words z)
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
    simp only [wrapYE, offAt, offAt_nil, Expr.arity]
    omega
  have hbase : compressedBase c (pk ++ [Step.compL, Step.tens_r]) 0 = compressedBase c pk 0 +
      leafCount ((concreteCat X).idPorts r₀.program (Section14Composite.leafPorts (concreteCat X) r₀.program p)) := by
    have hp := compressedSub_flatten (Cat := concreteCat X) (ws := r₀.program) hsub
    rw [← hc] at hp
    refine (compressedBase_append_at _ hp 0).trans ?_
    simp only [Disc.term, flatten, compressedBase]
    first | rfl | exact compressedBase_nil' _ _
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
          simp only [wrapYE, Expr.arity]; omega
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
        have hname := plusCross_key_name X rfl h hv hfront hd hpair hc hmem hone hlink rfl hXs hold frZ hfr hinv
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

/-- The crossings of a crossing wrap have no occurrence. -/
theorem occless_chi_of_shape {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} (wsr : WordProgram)
    (hs : PlusCrossChiShape (concreteCat X) wsr p chi Y) : Occless (flatten (concreteCat X) wsr chi) := by
  have hXD : ∀ (s : Bool) (qq : ℕ × Bool), Occless (Section14Composite.crossDualExpr (concreteCat X) wsr s [qq]) :=
    fun s qq => by
      simp [Occless, Section14Composite.crossDualExpr, PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev,
        PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, PlusCatalogue.idPorts]
  have hside : ∀ (qq : ℕ × Bool) (side : Option (Section14Composite.RotSide (plusDataKit X (routeBlocks X) (routeBanks X)))),
      Occless (flatten (concreteCat X) wsr (Section14Composite.sideChi (concreteCat X) wsr qq side)) := by
    intro qq side
    cases side with
    | none => exact occless_idPorts _ _ _
    | some sp =>
        exact ⟨⟨occless_idPorts _ _ _, occless_crossRight_one sp.side false qq⟩, hXD sp.side qq,
          occless_idPorts _ _ _⟩
  rcases hs with ⟨s, qq, -, rfl, -⟩ | ⟨oR, oL, qq, -, rfl, -⟩
  · exact ⟨⟨occless_idPorts _ _ _, occless_crossRight_one s false qq⟩,
      ⟨occless_idPorts _ _ _, occless_crossRight_one s false qq, occless_idPorts _ _ _⟩,
      hXD s qq, occless_idPorts _ _ _⟩
  · exact ⟨⟨occless_idPorts _ _ _, hside qq oL⟩, hside qq oR, occless_idPorts _ _ _⟩

/-- The ports of the crossings of a crossing wrap are colour letters. -/
theorem listed_port_of_shape {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} (wsr : WordProgram)
    (hs : PlusCrossChiShape (concreteCat X) wsr p chi Y) : (concreteCat X).Listed p := by
  rcases hs with ⟨s, qq, rfl, -, -⟩ | ⟨oR, oL, qq, rfl, -, -⟩
  · intro a ha
    simp only [Section14Composite.detPort, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact (concreteCat X).colourLetter_mem _ _
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · cases oR with
      | none => cases h
      | some sp =>
          simp only [Section14Composite.rotSideColours, Section14Composite.colourPair, List.mem_cons,
            List.mem_singleton, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> exact (concreteCat X).colourLetter_mem _ _
    · cases oL with
      | none => cases h
      | some sp =>
          simp only [Section14Composite.rotSideColours, Section14Composite.colourPair, List.mem_cons,
            List.mem_singleton, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> exact (concreteCat X).colourLetter_mem _ _

/-- The port of a colour letter has no kept letter. -/
theorem colourPort_not_kept (wsr : WordProgram) (s c : Bool) :
    (portWordAt ((concreteCat X).plusProgram wsr) ((concreteCat X).colourPort wsr s c) ++
      WordNode.dualWord (portWordAt ((concreteCat X).plusProgram wsr) ((concreteCat X).colourPort wsr s c))).all
      (fun a => !(𝐏𝐜) (𝐥𝐨 a)) = false := by
  have hw : portWordAt ((concreteCat X).plusProgram wsr) ((concreteCat X).colourPort wsr s c) =
      [(concreteCat X).colourLetter s c] := by
    simp [PlusCatalogue.colourPort, portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) wsr _
      ((concreteCat X).colourLetter_mem s c)]
  rw [hw]
  have hcol : (𝐏𝐜) (𝐥𝐨 ((concreteCat X).colourLetter s c)) = true := colF_colourLetter (Cat := concreteCat X) s c
  simp [hcol]

/-- **The crossings in the expansion of a crossing wrap**: the reader values there are those of the expansion. -/
theorem wrapYE_vals_chi {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} (eP : Expr (𝐔).signature wP wP')
    (cupE : Expr (𝐔).signature [] Cw) (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up))
    (ed : Expr (𝐔).signature up vd) (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)) {j : ℕ}
    (hj : j < Expr.arity chiE) :
    valsAt (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) μ (j + (4 + Expr.arity eP + Expr.arity cupE)) =
      valsAt chiE (castSourceLabInv h₁ _ μ.2.2).2.1.2.1 j := by
  rw [show j + (4 + Expr.arity eP + Expr.arity cupE) = (j + 1 + 1) + (1 + Expr.arity (Expr.tensor eP cupE)) by
    simp only [Expr.arity]; omega, valsAt_comp_right]
  have hv : valsAt (castSource h₁ (Expr.comp (Expr.tensor chiE (idsE Rd))
      (castSource (List.append_assoc Lw up Rd).symm (Expr.tensor (idsE Lw) (Expr.tensor ed (idsE Rd)))))) μ.2.2
      (j + 1 + 1) = valsAt (Expr.comp (Expr.tensor chiE (idsE Rd))
      (castSource (List.append_assoc Lw up Rd).symm (Expr.tensor (idsE Lw) (Expr.tensor ed (idsE Rd)))))
      (castSourceLabInv h₁ _ μ.2.2) (j + 1 + 1) := by
    unfold valsAt
    rw [labelVals_castSource_heq h₁ _ _ _ (castSourceLabInv_heq h₁ _ _)]
  rw [hv, valsAt_comp_left _ _ _ (by simp only [Expr.arity]; omega), valsAt_tensor_left _ _ _ hj]

end SymPlGH.Paper.Section14Record
