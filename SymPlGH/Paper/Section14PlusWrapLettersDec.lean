module

public import SymPlGH.Paper.Section14PlusWrapLetterRaw

/-!
# Lemma 14.36 at the table of `D⁺`: the letters of a band decoded from the data read off a tuple

The map `Ω` of a letter of a band reads the front word of the inner disc at the letter only through its lift
(`bandLetterMap_congr`), and the state moved by the letter does not read it (`bandLetterNext_congr`). So data of the
letters agreeing with those of a band up to the lift of the front words (`bandLetterEquiv`) give the same maps and the
same state at the inside (`threadMaps_congr_rel`, `threadNext_congr_rel`). The data read off a tuple (`PlusWrapRaw`)
are decoded with a word of the given lift (`bandCanonWord`, `plusWrapDec`); where they match the data of the letters of a
band (`PlusWrapRaw.Matches`) and the top labels of the regrouped inner discs are those of the code, the fold over them
has the maps `Ω` of the letters of the band (`plusWrapWB_threadMaps_raw`) and the state at the inside is the right lift
and the station of the wrapped disc (`plusWrapWB_next_raw`). So the branch of the wraps has the hypothesis `hact`
(`plusWrapWB_hact_raw`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

section Canon

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H)

open Classical in
/-- **A word of a given lift**: a word whose permutation is `g`, the empty word if there is none. -/
def bandCanonWord (g : H) : List (Fin n) :=
  if h : ∃ V : List (Fin n), wordPerm σ V = g then h.choose else []

/-- The word of the lift of a word has that lift. -/
theorem wordPerm_canonWord (V : List (Fin n)) : wordPerm σ (bandCanonWord σ (wordPerm σ V)) = wordPerm σ V := by
  have h : ∃ V' : List (Fin n), wordPerm σ V' = wordPerm σ V := ⟨V, rfl⟩
  unfold bandCanonWord
  split_ifs
  exact h.choose_spec

end Canon

section Equiv

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])

/-- **Two data of a letter of a band agree up to the lift of the front word of the inner disc.** -/
def bandLetterEquiv (d d' : BandLetterD (R := R) readers rc) : Prop :=
  d.1 = d'.1 ∧ d.2.1 = d'.2.1 ∧ d.2.2.1 = d'.2.2.1 ∧ wordPerm T.σ d.2.2.2 = wordPerm T.σ d'.2.2.2

variable {T readers rc}

/-- The state moved by a letter does not read the front word of the inner disc. -/
theorem bandLetterNext_congr {d d' : BandLetterD (R := R) readers rc} (h : bandLetterEquiv T readers rc d d') :
    bandLetterNext (M := M) T readers hreaders rc d = bandLetterNext (M := M) T readers hreaders rc d' := by
  funext st
  unfold bandLetterNext
  rw [h.2.2.1]

/-- The map `Ω` of a letter reads the front word of the inner disc only through its lift. -/
theorem bandLetterMap_congr {d d' : BandLetterD (R := R) readers rc} (h : bandLetterEquiv T readers rc d d') :
    bandLetterMap ML T mat A readers hreaders rc d = bandLetterMap ML T mat A readers hreaders rc d' := by
  obtain ⟨p, s, t, V⟩ := d
  obtain ⟨p', s', t', V'⟩ := d'
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3
  funext st
  have e : ∀ ρ : H, leftLift T.σ (V ++ [fb p.1]) ρ = leftLift T.σ (V' ++ [fb p.1]) ρ := fun ρ => by
    simp only [leftLift, wordPerm_append, h4]
  simp only [bandLetterMap, bandStageMap, e]

/-- The discrete datum of every letter of the data of a band is one of the discrete data. -/
theorem bandLetterData_fst_mem {w : List (Fin n)} : ∀ (Xs : List ι) (tL tRr : TSel readers)
    (ps : List (Σ x : ι, Expr.Labels R.Perms readers (bandG (rc x)) × R.Perms)) (d : BandLetterD (R := R) readers rc),
    d ∈ bandLetterData (w := w) Xs tL tRr ps → d.1 ∈ ps
  | [], _, _, _, _, h => by simp [bandLetterData] at h
  | [_], [], _, _, _, h => by simp [bandLetterData] at h
  | [_], _ :: _, [], _, _, h => by simp [bandLetterData] at h
  | [_], _ :: _, _ :: _, [], _, h => by simp [bandLetterData] at h
  | [_], _ :: _, _ :: _, p :: _, d, h => by
      simp only [bandLetterData, List.mem_singleton] at h
      subst h
      exact List.mem_cons_self
  | _ :: _ :: _, [], _, _, _, h => by simp [bandLetterData] at h
  | _ :: _ :: _, _ :: _, [], _, _, h => by simp [bandLetterData] at h
  | _ :: _ :: _, _ :: _, _ :: _, [], _, h => by simp [bandLetterData] at h
  | _ :: x' :: X, _ :: tL, _ :: tRr, p :: ps, d, h => by
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (bandLetterData_fst_mem (x' :: X) tL tRr ps d h)

end Equiv

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

section Rel

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {α β S : Type*}

/-- **Related letters with equal steps give equal maps.** -/
theorem threadMaps_congr_rel (Rl : α → β → Prop) (next : α → S → S) (Ωl : α → S → V →ₗ[K] V) (next' : β → S → S)
    (Ωl' : β → S → V →ₗ[K] V) (h : ∀ a b, Rl a b → next a = next' b ∧ Ωl a = Ωl' b) :
    ∀ (l : List α) (l' : List β), List.Forall₂ Rl l l' → ∀ s, threadMaps next Ωl l s = threadMaps next' Ωl' l' s
  | [], [], _, _ => rfl
  | a :: l, b :: l', List.Forall₂.cons hab hl, s => by
      simp only [threadMaps]
      rw [(h a b hab).1, (h a b hab).2, threadMaps_congr_rel Rl next Ωl next' Ωl' h l l' hl]

/-- **Related letters with equal steps give the same state at the inside.** -/
theorem threadNext_congr_rel (Rl : α → β → Prop) (next : α → S → S) (next' : β → S → S)
    (h : ∀ a b, Rl a b → next a = next' b) :
    ∀ (l : List α) (l' : List β), List.Forall₂ Rl l l' → ∀ s, threadNext next l s = threadNext next' l' s
  | [], [], _, _ => rfl
  | a :: l, b :: l', List.Forall₂.cons hab hl, s => by
      simp only [threadNext]
      rw [h a b hab, threadNext_congr_rel Rl next next' h l l' hl]

end Rel


/-- A relation along two lists with a property of the right members. -/
theorem forall₂_and_mem {α β : Type*} {Rl : α → β → Prop} {P : β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ Rl l l' → (∀ b ∈ l', P b) → List.Forall₂ (fun a b => Rl a b ∧ P b) l l'
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, b :: _, List.Forall₂.cons hab hl, hP =>
      List.Forall₂.cons ⟨hab, hP b List.mem_cons_self⟩ (forall₂_and_mem hl fun c hc => hP c (List.mem_cons_of_mem _ hc))

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.Paper.StepsDiscs
open SymPlGH.Evaluation.Odd.Record (TSel)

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

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐐𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding)
  (listBitEncoding (finBitEncoding (plusTDatum X (routeTyping X) (concExtra X)).slotWidth))
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐄𝐭" => DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)

/-! ## The decoding of the data read off a tuple -/

/-- **The datum of a letter decoded from the data read off a tuple**: the letter and the labels of its gate, the top
label `1` (the top part of the code gives the top label), the numbers of its ends and a word of the lift read. -/
def plusWrapDec (r : PlusWrapRaw X) : BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂) :=
  (⟨r.1.letter, r.2.1, 1⟩, r.2.2.1, r.2.2.2.1, bandCanonWord (𝐓𝐋𝐔).σ r.2.2.2.2)

section Branch

variable (ep : Program (Input D) (List 𝐄𝐭) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (e₀ : 𝐄𝐭)
  (lettersP : Program ((Input D × ℕ) × List (Fin 𝐝)) (List (PlusWrapRaw X)) 𝐐𝐁
    (listBitEncoding (finTypeBits (PlusWrapRaw X))))
  {nR nP r' : ℕ} (hD : nR * nP ≤ r') (hP : 0 < nP) (hR : 0 < nR) (dirs : Fin nR → (𝐌).PRow) (tops : Fin nP → 𝐏)

/-- **Data read off a tuple matching the datum of a letter decode, with the top label `tops g`, to a datum agreeing
with it up to the lift of the front word**, when its top label is `tops g`. -/
theorem plusWrapDec_equiv (r : PlusWrapRaw X) (d : BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂)) (hm : r.Matches X d) (g : Fin nP)
    (htop : d.1.2.2 = tops g) :
    bandLetterEquiv (𝐓𝐋𝐔) (𝐫𝐝) (𝐑𝐂) (plusWrapLetterDT X (plusWrapDec X) tops r g) d := by
  obtain ⟨⟨x, gl, top⟩, s, t, V⟩ := d
  obtain ⟨h1, h2, h3, h4⟩ := hm
  dsimp only at h1 h2 h3 h4 htop
  obtain ⟨hx, hgl⟩ := Sigma.mk.inj_iff.mp h1
  subst hx htop
  have hgl' := eq_of_heq hgl
  subst hgl'
  refine ⟨rfl, h2, h3, ?_⟩
  show wordPerm (𝐓𝐋𝐔).σ (bandCanonWord (𝐓𝐋𝐔).σ r.2.2.2.2) = wordPerm (𝐓𝐋𝐔).σ V
  rw [h4, wordPerm_canonWord]

set_option maxHeartbeats 1600000 in
/-- **The maps of the fold over the data read off a tuple are the maps of the letters of the band** they match, when
the top labels of the regrouped inner discs are `tops g`. -/
theorem plusWrapWB_threadMaps_raw (q : (Input D × ℕ) × List (Fin 𝐝)) (g : Fin nP) (vd : List (Fin (𝐔).letters))
    (Xs : List Letter) (tL tRr : TSel (𝐫𝐝))
    (ps : List (Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) x)) × 𝐏))
    (hraw : List.Forall₂ (PlusWrapRaw.Matches X) (lettersP.run q) (bandLetterData vd Xs tL tRr ps))
    (htop : ∀ p ∈ ps, p.2.2 = tops g) (s : 𝐎) :
    threadMaps (plusWrapLetterNext X (plusWrapDec X)) (fun a st => plusWrapLetterMapT X (plusWrapDec X) tops a st g)
        (lettersP.run q) s =
      threadMaps (bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)) (bandLetterMap (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂))
        (bandLetterData vd Xs tL tRr ps) s := by
  refine (threadMaps_map (fun a => plusWrapLetterDT X (plusWrapDec X) tops a g)
      (bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)) (bandLetterMap (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)) _ _).trans ?_
  refine threadMaps_congr_rel (bandLetterEquiv (𝐓𝐋𝐔) (𝐫𝐝) (𝐑𝐂)) _ _ _ _
    (fun a b h => ⟨bandLetterNext_congr _ h, bandLetterMap_congr _ _ _ _ h⟩) _ _ ?_ s
  refine List.forall₂_map_left_iff.mpr ((forall₂_and_mem (P := fun d => d ∈ bandLetterData vd Xs tL tRr ps) hraw
    (fun _ h => h)).imp fun r d h => ?_)
  exact plusWrapDec_equiv X tops r d h.1 g (htop _ (bandLetterData_fst_mem Xs tL tRr ps d h.2))

set_option maxHeartbeats 1600000 in
/-- **The state at the inside of the fold over the data read off a tuple is the right lift and the station of the
wrapped disc**, when they match the data of the letters of a band. -/
theorem plusWrapWB_next_raw (q : (Input D × ℕ) × List (Fin 𝐝)) (vd : List (Fin (𝐔).letters))
    (Xs : List Letter) (tL tRr : TSel (𝐫𝐝))
    (ps : List (Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) x)) × 𝐏))
    (hraw : List.Forall₂ (PlusWrapRaw.Matches X) (lettersP.run q) (bandLetterData vd Xs tL tRr ps))
    (hne : Xs ≠ []) (hL : tL.length = Xs.length) (hRr : tRr.length = Xs.length) (hps : ps.length = Xs.length)
    (s : 𝐎) :
    threadNext (plusWrapLetterNext X (plusWrapDec X)) (lettersP.run q) s =
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) tRr s.1, bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) tRr s.1 s.2) := by
  refine (threadNext_congr_rel (PlusWrapRaw.Matches X) _ (bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂))
    (fun r d h => ?_) _ _ hraw s).trans
    (threadNext_bandLetterData _ _ Xs s.1 tL tRr s.2 ps hne hL hRr hps)
  funext st
  show bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (plusWrapDec X r) st = _
  unfold bandLetterNext
  rw [show (plusWrapDec X r).2.2.1 = d.2.2.1 from h.2.2.1]

/-- The labels of the letters of a band read off labels of its expansion read with mirrors (`bandStageData`). -/
local notation "𝐒𝐃" => fun Xs ed ρ tRr μ => bandStageData (laws := plusTD_laws X (routeTyping X) (concExtra X))
  (mat := 𝐦) (A := 𝐀) (𝐓𝐋𝐔) (𝐚𝐜𝐭) (𝐫𝐝) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ρ tRr (plusBandLab Xs ed μ)

set_option maxHeartbeats 3200000 in
/-- **The directions met by the fold are among the directions, from the maps of the fold** (as `plusWrapWB_hclose`):
when at every top part with the top `ki` the maps of the fold over the data read off the tuple are the maps `Ω` of the
letters of the band (`bandStages`). -/
theorem plusWrapWB_hclose_of_maps (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (hdir : Set.range (plusDir X Cf finite N) ⊆ Set.range dirs) (q : (Input D × ℕ) × List (Fin 𝐝))
    (Xs : List Letter) (hne : Xs ≠ []) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed)))
    (tL tX tRr : TSel (𝐫𝐝)) (htL : tL.letters = bandLeftW (𝐥𝐨) Xs)
    (htR : tRr.letters = Xs.map fun x => 𝐥𝐨 (dualLetter x)) (htX : tX.letters = vd)
    (hc : (plusTDatum X (routeTyping X) (concExtra X)).LiftConsistentNode
      (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X (routeTyping X) (concExtra X))) (𝐦) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝)
      ((plusWrapStationP X ep e₀).run q).1 ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed)) μ)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (bandFront tL tX tRr)
      (leftLift (𝐓𝐋𝐔).σ (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs))
        ((plusWrapStationP X ep e₀).run q).1), (𝐌).isLine y.1)
    (hch : BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) tRr ((plusWrapStationP X ep e₀).run q).1
      ((plusWrapStationP X ep e₀).run q).2)
    (vi : (𝐌).PRow) (hvi : vi = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫)
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) tRr ((plusWrapStationP X ep e₀).run q).1) ((𝐔).toMirrors ed)
      (plusBandInner Xs ed μ) tX htX
      (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) tRr ((plusWrapStationP X ep e₀).run q).1
        ((plusWrapStationP X ep e₀).run q).2))
    (ki : 𝐏)
    (hmaps : ∀ e : Fin (nR * nP), plusCodeTop hP tops (Fin.castLE hD e) = ki →
      threadMaps (plusWrapLetterNext X (plusWrapDec X))
          (fun a st => plusWrapLetterMapT X (plusWrapDec X) tops a st e.modNat) (lettersP.run q)
          ((plusWrapStationP X ep e₀).run q) =
        bandStages (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ((plusWrapStationP X ep e₀).run q).1
          tL tRr ((plusWrapStationP X ep e₀).run q).2 (plusBandLab Xs ed μ)) :
    ∀ e : Fin (nR * nP), (∃ a : 𝐊𝐤, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki → ∀ j < (lettersP.run q).length,
        dirSteps 𝐊𝐤 ((threadMaps (plusWrapLetterNext X (plusWrapDec X))
          (fun a st => plusWrapLetterMapT X (plusWrapDec X) tops a st e.modNat)
          (lettersP.run q) ((plusWrapStationP X ep e₀).run q)).drop j)
          (plusCodeDir hP hR dirs (Fin.castLE hD e)) ∈ Set.range dirs := by
  intro e ⟨a, ha, hva⟩ hte j hj
  have hm := hmaps e hte
  have hj' : j < (bandStages (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) ((𝐔).toMirrors ed) Xs
      ((plusWrapStationP X ep e₀).run q).1 tL tRr ((plusWrapStationP X ep e₀).run q).2
      (plusBandLab Xs ed μ)).length := by
    rw [← hm, threadMaps_length]
    exact hj
  rw [hm]
  have hfs : (bandStages (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) ((𝐔).toMirrors ed) Xs
      ((plusWrapStationP X ep e₀).run q).1 tL tRr ((plusWrapStationP X ep e₀).run q).2
      (plusBandLab Xs ed μ)).drop j ≠ [] := by
    intro h0
    rw [List.drop_eq_nil_iff] at h0
    omega
  rw [← dirSteps_smul_of_ne _ hfs ha, ← hva, dirSteps_eq_lineDir_linComp _ hfs, hvi]
  exact hdir (bandStages_drop_dir (𝐑𝐂) (plusTwist_lawsAct X (routeTyping X) (concExtra X))
    (plus_twistsLettersU X (routeTyping X) (concExtra X)) ((𝐔).toMirrors ed) tX htX (plusDir X Cf finite N)
    (fun Xs' ρ μ' tw hw hl' c => plusBandX_dir_mem_plusDir X Cf finite N ed Xs' ρ μ' tw hw hl' c) Xs
    ((plusWrapStationP X ep e₀).run q).1 tL tRr hne htL htR ((plusWrapStationP X ep e₀).run q).2
    (plusBandLab Xs ed μ) (consistent_labEq _ _ μ hc) hl hch j hj')

set_option maxHeartbeats 3200000 in
/-- **The map of the branch of the wraps has the hypothesis `hact` at the data read off a tuple** (Rule 2 along a
band, Lemma 14.51, with Lemma 14.56): as `plusWrapWB_hact_band`, with the letters printed by `lettersP` decoded by
`plusWrapDec`, where they match the data of the letters of the band (`PlusWrapRaw.Matches`) and the top labels of the
regrouped inner discs are `ki`. -/
theorem plusWrapWB_hact_raw (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (hdir : Set.range (plusDir X Cf finite N) ⊆ Set.range dirs) (q : (Input D × ℕ) × List (Fin 𝐝))
    (Xs : List Letter) (hne : Xs ≠ []) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed)))
    (tL tX tRr : TSel (𝐫𝐝)) (htL : tL.letters = bandLeftW (𝐥𝐨) Xs)
    (htR : tRr.letters = Xs.map fun x => 𝐥𝐨 (dualLetter x)) (htX : tX.letters = vd)
    (hc : (plusTDatum X (routeTyping X) (concExtra X)).LiftConsistentNode
      (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X (routeTyping X) (concExtra X))) (𝐦) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝)
      ((plusWrapStationP X ep e₀).run q).1 ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed)) μ)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (bandFront tL tX tRr)
      (leftLift (𝐓𝐋𝐔).σ (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs))
        ((plusWrapStationP X ep e₀).run q).1), (𝐌).isLine y.1)
    (hch : BandChain (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) tRr ((plusWrapStationP X ep e₀).run q).1
      ((plusWrapStationP X ep e₀).run q).2)
    (vi : (𝐌).PRow) (hvi : vi = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫)
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) tRr ((plusWrapStationP X ep e₀).run q).1) ((𝐔).toMirrors ed)
      (plusBandInner Xs ed μ) tX htX
      (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) tRr ((plusWrapStationP X ep e₀).run q).1
        ((plusWrapStationP X ep e₀).run q).2))
    (vw : (𝐌).PRow) (kw ki : 𝐏)
    (hraw : List.Forall₂ (PlusWrapRaw.Matches X) (lettersP.run q)
      (bandLetterData vd Xs tL tRr ((𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ)))
    (htop : ∀ p ∈ (𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ, p.2.2 = ki)
    (hΩ : ∃ c : 𝐊𝐤, c ≠ 0 ∧ vw = c • bandComp (bandMapsOf
          (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (w := vd) Xs ((plusWrapStationP X ep e₀).run q).1 tL tRr
          ((plusWrapStationP X ep e₀).run q).2 ((𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ)) vi)
    (hvw : vw ≠ 0) (hk : kw = ki) :
    ∀ e : Fin (nR * nP), (∃ a : 𝐊𝐤, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki →
      (∃ b : 𝐊𝐤, b ≠ 0 ∧ vw = b • plusCodeDir hP hR dirs (Fin.castLE hD
          (threadRun (plusWrapLetterNext X (plusWrapDec X))
            (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapT X (plusWrapDec X) tops))
            (lettersP.run q) ((plusWrapStationP X ep e₀).run q) e))) ∧
        plusCodeTop hP tops (Fin.castLE hD
          (threadRun (plusWrapLetterNext X (plusWrapDec X))
            (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapT X (plusWrapDec X) tops))
            (lettersP.run q) ((plusWrapStationP X ep e₀).run q) e)) = kw := by
  have hLl : tL.length = Xs.length := by
    simpa [TSel.letters, bandLeftW] using congrArg List.length htL
  have hRl : tRr.length = Xs.length := by
    simpa [TSel.letters] using congrArg List.length htR
  have hps := bandStageData_length (laws := plusTD_laws X (routeTyping X) (concExtra X)) (mat := 𝐦) (A := 𝐀)
    (T := 𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ((plusWrapStationP X ep e₀).run q).1 tRr
    (plusBandLab Xs ed μ) hRl
  have hB : ∀ e : Fin (nR * nP), plusCodeTop hP tops (Fin.castLE hD e) = ki →
      threadMaps (plusWrapLetterNext X (plusWrapDec X))
          (fun a st => plusWrapLetterMapT X (plusWrapDec X) tops a st e.modNat) (lettersP.run q)
          ((plusWrapStationP X ep e₀).run q) =
        bandMapsOf (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (w := vd) Xs ((plusWrapStationP X ep e₀).run q).1 tL tRr
          ((plusWrapStationP X ep e₀).run q).2 ((𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ) := by
    intro e hte
    have htop' : ∀ p ∈ (𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ, p.2.2 = tops e.modNat := by
      rw [← plusCodeTop_castLE hD hP tops e, hte]
      exact htop
    exact (plusWrapWB_threadMaps_raw X lettersP tops q e.modNat vd Xs tL tRr _ hraw htop' _).trans
      (bandMapsOf_eq_threadMaps _ _ _ _ _ Xs _ tL tRr _ _).symm
  intro e he hte
  have hlne : lettersP.run q ≠ [] := by
    intro h0
    have h1 := hraw.length_eq
    rw [h0, List.length_nil, bandLetterData_length Xs tL tRr _ hLl hRl hps] at h1
    exact hne (List.eq_nil_of_length_eq_zero h1.symm)
  exact plusWrap_hact_of_foldT_ne hD hP hR dirs tops (plusWrapLetterMapT X (plusWrapDec X) tops) (lettersP.run q)
    hlne _ vw vi kw ki hvw hk
    (fun e' hte' => by rw [hB e' hte']; exact hΩ)
    (plusWrapWB_hclose_of_maps X ep e₀ lettersP hD hP hR dirs tops Cf finite N hdir q Xs hne ed μ tL tX tRr htL htR
      htX hc hl hch vi hvi ki (fun e' hte' => (hB e' hte').trans (bandMapsOf_stageData _ _ Xs _ tL tRr _ _)))
    e he hte

end Branch

end SymPlGH.Paper.Section14Record
