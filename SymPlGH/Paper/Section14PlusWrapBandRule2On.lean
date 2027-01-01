module

public import SymPlGH.Paper.Section14PlusWrapKeyRule2On
public import SymPlGH.Paper.Section14PlusWrapBandKeyValOn
public import SymPlGH.Paper.Section14PlusWrapBandRule2
public import SymPlGH.Paper.Section14PlusDiscWrapIdentityBand

/-!
# (14.wrap) at the key of a wrap by a band, at a closed text (proof of Lemma 14.36, Rule 2)

At a key whose disc is a wrap by a band of old letters, the value of the key is the station row of the expansion of the
band (`plusKeyDiscSumOn_band_val`), read in the signature with mirrors as the wrap by the band with the read cups with
mirrors (`plusBandLab`); its front splits into the numbers of the left letters, of the front inside and of the right
letters (`frontOfNums_band`). When the slots at the two ends of every letter match (`PlusBandSlots`), (14.wrap) along the
band (`plusBand_ne_zero_iff`) gives (14.wrap) at the key against the station row of the wrapped disc at the lift past
the right letters and the station reached through their matchings (`plusKeyDiscSumOn_band_ne_zero_iff`).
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
  ws (c)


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
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    ClosedTextOn X ws c → ℕ → Bool)


section Fronts

variable {n : ℕ} {readers : Fin n → ℕ}

omit [Nonempty (Fin q)] [Fintype 𝐕] [DecidableEq 𝐕] in
/-- The numbers of a front depend on the numbers at its places only. -/
theorem frontOfNums_congr : ∀ (ls : List (Fin n)) {f g : ℕ → ∀ a, Fin (readers a)},
    (∀ m < ls.length, f m = g m) → frontOfNums ls f = frontOfNums ls g
  | [], _, _, _ => rfl
  | a :: w, f, g, h => by
      change ⟨a, f 0 a⟩ :: frontOfNums w (fun k => f (k + 1)) = ⟨a, g 0 a⟩ :: frontOfNums w (fun k => g (k + 1))
      rw [h 0 (by simp), frontOfNums_congr w (fun m hm => h (m + 1) (by simp; omega))]

omit [Nonempty (Fin q)] [Fintype 𝐕] [DecidableEq 𝐕] in
/-- The numbers of a front read backwards are the numbers of the reversed front at the reversed places. -/
theorem frontOfNums_reverse : ∀ (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)),
    (frontOfNums ls f).reverse = frontOfNums ls.reverse (fun m => f (ls.length - 1 - m))
  | [], _ => rfl
  | a :: w, f => by
      change (⟨a, f 0 a⟩ :: frontOfNums w (fun k => f (k + 1))).reverse = _
      rw [List.reverse_cons, frontOfNums_reverse w, List.reverse_cons, frontOfNums_append]
      simp only [List.length_reverse, List.length_cons]
      congr 1
      · exact frontOfNums_congr _ (fun m hm => by
          simp only [List.length_reverse] at hm
          congr 1
          omega)
      · exact frontOfNums_congr [a] (f := fun _ => f 0) (g := fun k => f (w.length + 1 - 1 - (k + w.length)))
          (fun m hm => by
            simp only [List.length_singleton, Nat.lt_one_iff] at hm
            subst hm
            show f 0 = f (w.length + 1 - 1 - (0 + w.length))
            congr 1
            omega)

omit [Nonempty (Fin q)] [Fintype 𝐕] [DecidableEq 𝐕] in
/-- **The numbers of the front of a wrap by a band split into the left letters, the front inside and the right
letters** (the latter from the outside in). -/
theorem frontOfNums_band {ι : Type} (fa fb : ι → Fin n) (Xs : List ι) (vd : List (Fin n))
    (F : ℕ → ∀ a, Fin (readers a)) :
    frontOfNums (bandLeftW fa Xs ++ (vd ++ bandRightW fb Xs)) F =
      bandFront (frontOfNums (bandLeftW fa Xs) F) (frontOfNums vd (fun m => F (m + Xs.length)))
        (frontOfNums (Xs.map fb) (fun m => F (Xs.length + vd.length + (Xs.length - 1 - m)))) := by
  rw [frontOfNums_append, frontOfNums_append, bandRightW_eq_reverse]
  simp only [bandFront]
  rw [frontOfNums_reverse]
  simp only [bandLeftW, List.length_map]
  congr 2
  refine frontOfNums_congr _ (fun m hm => ?_)
  simp only [List.length_reverse, List.length_map] at hm
  congr 1
  omega

end Fronts

/-- The station row of the expansion of a band read with mirrors, at the labels read on the wrap by the band with the
read cups with mirrors. -/
theorem plus_stationRow_bandMirror (Xs : List Letter) {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed))) (ρ : Equiv.Perm 𝐕)
    (tw : TSel (𝐫𝐝)) (hw : tw.letters = bandLeftW 𝐥𝐨 Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs))
    (c : Fin (𝐌).blocks) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed)) μ
        tw hw c =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ (bandX (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x))
        (fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)) Xs ((𝐔).toMirrors ed))
        (plusBandLab Xs ed μ) tw hw c :=
  stationRow_labEq _ (toMirrors_plusBandX X (routeTyping X) (concExtra X) Xs ed) μ tw hw c

/-- The station row at equal numbers of the front. -/
theorem plus_stationRow_tw {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).withMirrors.signature u v)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) e) {tw tw' : TSel (𝐫𝐝)} (h : tw = tw') (hw : tw.letters = v) (hw' : tw'.letters = v)
    (ρ : Equiv.Perm 𝐕) (c : Fin (𝐌).blocks) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ e μ tw hw c = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ e μ tw' hw' c := by
  subst h
  rfl

/-- The consistency along an equality of expressions with equal labels. -/
theorem plus_consistent_heq {u v : List (Fin (𝐔).letters)} {e e' : Expr (𝐔).signature u v} (h : e = e')
    (l : Expr.Labels 𝐏 (𝐫𝐝) e) (l' : Expr.Labels 𝐏 (𝐫𝐝) e') (hl : HEq l l') (ρ : Equiv.Perm 𝐕)
    (hc : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ
      ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e l)) :
    (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ
      ((𝐔).toMirrors e') ((𝐔).labelsToMirrors e' l') := by
  subst h
  cases hl
  exact hc

/-- The colour turns of the wrapped disc of a band standing at the coordinate `o`. -/
abbrev plusBandQ (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (Xs : List Letter) (o : ℕ) : ℕ → Bool :=
  fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀) ws c
    (i + bandOff (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X)) Xs + o)

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at the key of a wrap by a band, at a closed text** (Lemma 14.51 along a band and the identity (14.wrap)
of the proof of Lemma 14.36): at a key of the list of the fold of `Δ` whose disc is `.wrap [] Xs (.ident Xs) da` by a
band of old letters with an old front, at a tuple of `Inv` naming the labels `ℓ`, when at the data of the key the slots
at the two ends of every letter match (`PlusBandSlots`, the numbers of the left letters those of the key, of the right
letters those of the key from the outside in) and the value of the key `Ki` of the wrapped disc is the station row of
the wrapped disc at the lift past the right letters, the station reached through their matchings and the numbers of the
front of the key between the left and the right letters (`hW`), the value of the key does not vanish exactly when that
of `Ki` does not. -/
theorem plusKeyDiscSumOn_band_ne_zero_iff {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Xs : List Letter}
    (hne : Xs ≠ []) (hk : k.1 = .wrap [] Xs (.ident Xs) da)
    (hXs : ∀ a ∈ Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    {z : t.Tuple} (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (Ki : PlusKeyDiscZOn X r₀ t words)
    (hW : ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.E
          (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1) →
      PlusBandSlots X (routeTyping X) (concExtra X)
          ((𝐔).toMirrors (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed))
          Xs k.2.2.1 (frZ r₀ t k z) (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m))) k.2.2.2
          (plusBandLab Xs (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed) ((𝐔).labelsToMirrors _
            (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed (plusBandQ X r₀ (ws := ws) (c := c) Xs o)
              (lab z)))) ∧
        Ki.val ℓ = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫)
          (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
            (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1)
          ((𝐔).toMirrors (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed))
          (bandInner (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x))
            (fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)) Xs
            ((𝐔).toMirrors (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed))
            (plusBandLab Xs (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed) ((𝐔).labelsToMirrors _
              (bandDropLab (plusRC X (routeTyping X) (concExtra X)) Xs ed (plusBandQ X r₀ (ws := ws) (c := c) Xs o)
                (lab z)))))
          (frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length))) (frontOfNums_letters _ _)
          (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
            (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 k.2.2.2)) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t k (words := words)).val ℓ ≠ 0 ↔ Ki.val ℓ ≠ 0 := by
  obtain ⟨vd, ed, pd, lab, W, o, hD, hdisc, hfree, hval⟩ :=
    plusKeyDiscSumOn_band_val X hid frZ dfl (words := words) hws hex hne hk hXs hold hz
  obtain ⟨hslots, hinner⟩ := hW vd ed pd lab W o hD hdisc
  obtain ⟨hρ, hofront⟩ := plusKey_discAt_lift_front_on X hws (hid r₀ t) h hv hd hR hmem hfold hdisc
  have hc0 := plusDiscAt_drop_consistent (hE := t.hE) (hid r₀ t) (words := words) hinv hdisc
    (fun i => (𝐜𝐪 r₀) (i + o))
  rw [hρ] at hc0
  have hc1 := plus_consistent_heq X (dropReads_bandX (plusRC X (routeTyping X) (concExtra X)) Xs ed _ hfree) _ _
    (dropLab_bandX_heq (plusRC X (routeTyping X) (concExtra X)) Xs ed _ hfree (lab z)) _ hc0
  have hc2 := consistent_labEq k.2.2.1 (toMirrors_plusBandX X (routeTyping X) (concExtra X) Xs
    (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed)) _ hc1
  have hword := frontOfNums_band (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Xs vd (frZ r₀ t k z)
  have hlet : ∀ a ∈ (bandFront (frontOfNums (bandLeftW (𝐥𝐨) Xs) (frZ r₀ t k z))
      (frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length)))
      (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m))))).letters,
      (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    intro a ha
    rw [← hword, frontOfNums_letters] at ha
    exact hofront a ha
  have hlin : ∀ x ∈ Xs, (∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 x))) ∧
      ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter x))) :=
    fun x hx => ⟨fun l => plusLifted_isLine_old X (routeTyping X) (concExtra X) l _
        (hofront _ (List.mem_append_left _ (List.mem_map_of_mem hx))),
      fun l => plusLifted_isLine_old X (routeTyping X) (concExtra X) l _
        (hofront _ (List.mem_append_right _ (List.mem_append_right _ (by
          rw [bandRightW_eq_reverse, List.mem_reverse]
          exact List.mem_map_of_mem (f := fun x => 𝐥𝐨 (dualLetter x)) hx))))⟩
  have hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (bandFront (frontOfNums (bandLeftW (𝐥𝐨) Xs) (frZ r₀ t k z))
      (frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length)))
      (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))))
      (leftLift (𝐓𝐋𝐔).σ (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs)) k.2.2.1),
      (𝐌).isLine y.1 := by
    intro y hy
    obtain ⟨l, a, ha, heq⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ _ y hy
    rw [heq]
    exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l a (hlet a ha)
  rw [hval, hinner]
  refine Iff.trans (Eq.to_iff (congrArg (· ≠ 0) ((plus_stationRow_bandMirror X Xs
    (dropReads (plusBandQ X r₀ (ws := ws) (c := c) Xs o) ed) _ _ _ _ _).trans
    (plus_stationRow_tw X _ _ hword _ (by rw [← hword]; exact frontOfNums_letters _ _) _ _)))) ?_
  exact plusBand_ne_zero_iff X (routeTyping X) (concExtra X) _ _ (frontOfNums_letters _ _) Xs k.2.2.1 _ _ k.2.2.2 _
    hne hc2 hlin hl hslots _

end SymPlGH.Paper.Section14Record
