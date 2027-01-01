module

public import SymPlGH.Paper.Section14PlusWrapChooseWB
public import SymPlGH.Paper.Section14PlusWrapFoldNe
public import SymPlGH.Paper.Section14PlusDirectionsPlusCong
public import SymPlGH.Paper.Section14PlusLocalMatrixBank

/-!
# The directions along the letters of a band are directions of the expansion (Lemma 14.51, Lemma 14.56)

Along a band, the composite of the maps `Ω` of the letters after the first `j` of them at the value of the wrapped
disc is the value of the wrap by the rest of the band (Rule 2 along the rest, `bandX_stationRow`), at its regrouped
labels, its right lift and its station. So when one list of directions contains the directions of all the wraps by
bands around the wrapped disc, it contains the direction of every such partial composite (`bandStages_drop_dir`). The
wraps of `D⁺` by bands have the empty port, so the directions of the expansion `plusDir N` contain them
(`plusBandX_dir_mem_plusDir`), at every bound `N`.

So the choice of a wrap by the fold over the letters of its band meets only directions of the list at every tail of
the letters (`plusWrapWB_hclose`), and its map has the hypothesis `hact` (`plusWrapWB_hact_ne`, `plusWrapWB_hact_band`)
at every list of directions containing those of the expansion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section14Record (lineDir)

section Partial

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])

/-- The letters of the front of a wrap by a band. -/
theorem bandFront_letters {w : List (Fin n)} (Xs : List ι) (tL tX tRr : TSel readers) (htL : tL.letters = bandLeftW fa Xs)
    (htR : tRr.letters = Xs.map fb) (htX : tX.letters = w) :
    (bandFront tL tX tRr).letters = bandLeftW fa Xs ++ (w ++ bandRightW fb Xs) := by
  rw [bandRightW_eq_reverse, ← htR, ← htX, ← htL]
  simp [bandFront, TSel.letters, List.map_reverse]

set_option maxHeartbeats 3200000 in
/-- **The directions of the partial composites along a band** (Lemma 14.51 along the rest of the band): when the
directions `dir` contain the direction of the value of every wrap by a band around `Y` whose front letters are lines,
at consistent labels of the expansion of the wrap by `Xs`, the front letters being lines and the matchings of the
right letters defined, the composite of the maps of the letters after the first `j` at the value of `Y` has its
direction in `dir`, for every `j` short of the number of the maps. -/
theorem bandStages_drop_dir (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {w : List (Fin n)}
    (Y : Expr S [] w) (tX : TSel readers) (htX : tX.letters = w) {r : ℕ} (dir : Fin r → M.PRow)
    (hcov : ∀ (Xs' : List ι) (ρ : H) (μ : Expr.Labels R.Perms readers (bandX rc Xs' Y)) (tw : TSel readers)
      (hw : tw.letters = bandLeftW fa Xs' ++ (w ++ bandRightW fb Xs')),
      (∀ y ∈ T.selWord readers hreaders tw (leftLift T.σ (bandLeftW fa Xs' ++ (w ++ bandRightW fb Xs')) ρ),
        M.isLine y.1) → ∀ c : Fin M.blocks,
      lineDir L.K (stationRow ML T mat A readers hreaders ρ (bandX rc Xs' Y) μ tw hw c) ∈ Set.range dir) :
    ∀ (Xs : List ι) (ρ : H) (tL tRr : TSel readers), Xs ≠ [] → tL.letters = bandLeftW fa Xs →
      tRr.letters = Xs.map fb → ∀ (c : Fin M.blocks) (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (bandX rc Xs Y) μ →
      (∀ y ∈ T.selWord readers hreaders (bandFront tL tX tRr)
        (leftLift T.σ (bandLeftW fa Xs ++ (w ++ bandRightW fb Xs)) ρ), M.isLine y.1) →
      BandChain T readers hreaders tRr ρ c →
      ∀ j < (bandStages ML T mat A act readers hreaders rc Y Xs ρ tL tRr c μ).length,
        lineDir L.K (bandComp ((bandStages ML T mat A act readers hreaders rc Y Xs ρ tL tRr c μ).drop j)
          (stationRow ML T mat A readers hreaders (bandInLift T readers tRr ρ) Y (bandInner rc Xs Y μ) tX htX
            (bandInStation T readers hreaders tRr ρ c))) ∈ Set.range dir
  | [], _, _, _, hne, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | Xs, ρ, tL, tRr, hne, htL, htR, c, μ, hc, hl, hch, 0, _ => by
      have hw := bandFront_letters Xs tL tX tRr htL htR htX
      rw [List.drop_zero, ← bandX_stationRow rc hA hT Y tX htX Xs ρ tL tRr hne htL htR c μ hc hl hch hw]
      exact hcov Xs ρ μ _ hw hl c
  | [x], ρ, tL, tRr, _, htL, htR, c, μ, _, _, _, k + 1, hj => by
      rcases tL with _ | ⟨⟨a, i⟩, _ | ⟨_, _⟩⟩ <;> simp [bandLeftW, TSel.letters] at htL
      rcases tRr with _ | ⟨⟨b, j⟩, _ | ⟨_, _⟩⟩ <;> simp [TSel.letters] at htR
      simp [bandStages] at hj
  | x :: x' :: X, ρ, tL, tRr, _, htL, htR, c, μ, hc, hl, hch, k + 1, hj => by
      rcases tL with _ | ⟨⟨a, i⟩, tL⟩ <;> simp [bandLeftW, TSel.letters] at htL
      rcases tRr with _ | ⟨⟨b, j⟩, tRr⟩ <;> simp [TSel.letters] at htR
      obtain ⟨rfl, htL⟩ := htL
      obtain ⟨rfl, htR⟩ := htR
      have hL : TSel.letters tL = bandLeftW fa (x' :: X) := by
        simpa [bandLeftW, TSel.letters] using htL
      have hR : TSel.letters tRr = (x' :: X).map fb := by
        simpa [TSel.letters] using htR
      have hf : bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr) =
          [⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩]) := by
        simp [bandFront]
      have htX' := bandFront_letters (x' :: X) tL tX tRr hL hR htX
      have hV : bandLeftW fa (x :: x' :: X) ++ (w ++ bandRightW fb (x :: x' :: X)) =
          [fa x] ++ ((bandLeftW fa (x' :: X) ++ (w ++ bandRightW fb (x' :: X))) ++ [fb x]) := by
        simp [bandLeftW, bandRightW, List.append_assoc]
      have hl' : ∀ y ∈ T.selWord readers hreaders ([⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩]))
          (leftLift T.σ ([fa x] ++ ((bandLeftW fa (x' :: X) ++ (w ++ bandRightW fb (x' :: X))) ++ [fb x])) ρ),
          M.isLine y.1 := by
        rw [← hf, ← hV]
        exact hl
      have ih := bandStages_drop_dir hA hT Y tX htX dir hcov (x' :: X) (leftLift T.σ [fb x] ρ) tL tRr
        (List.cons_ne_nil _ _) hL hR _ _ (bandNext_consistent rc hA ρ x x' X Y μ hc)
        (fun y hy => hl' y (selWord_inner_sub ρ _ _ i j _ htX' y hy)) hch.2 k
      simp only [bandStages, List.length_cons, Nat.add_lt_add_iff_right] at hj ⊢
      rw [← bandInner_bandNext (laws := laws) (mat := mat) (A := A) (T := T) (act := act) rc ρ x x' X Y μ]
      exact ih hj

/-- The discrete data of the letters of a band are one for each letter. -/
theorem bandStageData_length {w : List (Fin n)} (Y : Expr S [] w) : ∀ (Xs : List ι) (ρ : H) (tRr : TSel readers)
    (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)), tRr.length = Xs.length →
    (bandStageData (laws := laws) (mat := mat) (A := A) T act readers rc Y Xs ρ tRr μ).length = Xs.length
  | [], _, _, _, _ => rfl
  | [_], _, [], _, h => by simp at h
  | [_], _, _ :: _, _, _ => rfl
  | _ :: _ :: _, _, [], _, h => by simp at h
  | x :: x' :: X, ρ, t :: tRr, μ, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [bandStageData, List.length_cons]
      rw [bandStageData_length Y (x' :: X) _ tRr _ h, List.length_cons]

end Partial

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {Lf : ExactFieldPresentation} {R : RecordDatum Lf} {n : ℕ} {ι : Type} {readers : Fin n → ℕ}
  {S : CouponSignature n} {fa fb : ι → Fin n} {rc : ∀ x, Expr S [] [fa x, fb x]}

/-- The data of the letters of a band are one for each letter. -/
theorem bandLetterData_length {w : List (Fin n)} : ∀ (Xs : List ι) (tL tRr : TSel readers)
    (ps : List (Σ x : ι, Expr.Labels R.Perms readers (bandG (rc x)) × R.Perms)),
    tL.length = Xs.length → tRr.length = Xs.length → ps.length = Xs.length →
    (bandLetterData (w := w) Xs tL tRr ps).length = Xs.length
  | [], _, _, _, _, _, _ => by simp [bandLetterData]
  | [_], [_], [_], [_], _, _, _ => rfl
  | [_], [], _, _, h, _, _ => by simp at h
  | [_], _ :: _ :: _, _, _, h, _, _ => by simp at h
  | [_], [_], [], _, _, h, _ => by simp at h
  | [_], [_], _ :: _ :: _, _, _, h, _ => by simp at h
  | [_], [_], [_], [], _, _, h => by simp at h
  | [_], [_], [_], _ :: _ :: _, _, _, h => by simp at h
  | _ :: _ :: _, [], _, _, h, _, _ => by simp at h
  | _ :: _ :: _, _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _ :: _, _ :: _, _ :: _, [], _, _, h => by simp at h
  | _ :: x' :: X, _ :: tL, _ :: tRr, _ :: ps, hL, hR, hP => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hL hR hP
      show (bandLetterData (w := w) (x' :: X) tL tRr ps).length + 1 = _
      rw [bandLetterData_length (x' :: X) tL tRr ps hL hR hP]
      simp

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.Paper.StepsDiscs
open SymPlGH.Evaluation.Odd.Record (TSel)

/-- The maps of the letters are one for each letter. -/
theorem threadMaps_length {K V : Type} [Field K] [AddCommGroup V] [Module K V] {α S : Type*} (next : α → S → S)
    (Ωl : α → S → V →ₗ[K] V) : ∀ (l : List α) (s : S), (threadMaps next Ωl l s).length = l.length
  | [], _ => rfl
  | _ :: l, s => by simp only [threadMaps, List.length_cons, threadMaps_length next Ωl l]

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

/-! ## The wraps by bands have their directions among the directions of the expansion -/

/-- **The direction of the value of a wrap of `D⁺` by a band is a direction of the expansion** (Lemma 14.56): the
expansion of the wrap read with mirrors is the image of the expansion `plusBandX` of `D⁺`, which has the empty port,
at labels carried from labels of it. -/
theorem plusBandX_dir_mem_plusDir (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd) (Xs : List Letter)
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (bandX (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐑𝐂) Xs ((𝐔).toMirrors ed)))
    (tw : TSel (𝐫𝐝)) (hw : tw.letters = bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs))
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw
      (leftLift (𝐓𝐋𝐔).σ (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs)) ρ), (𝐌).isLine y.1)
    (c : Fin (𝐌).blocks) :
    lineDir 𝐊𝐤 (stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ
      (bandX (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐑𝐂) Xs ((𝐔).toMirrors ed)) μ tw hw c) ∈
      Set.range (plusDir X Cf finite N) := by
  have h := stationRow_labEq (ML := 𝐌𝐋) (T := 𝐓𝐋𝐔) (mat := 𝐦) (A := 𝐀) (hreaders := 𝐡𝐫) ρ
    (toMirrors_plusBandX X (routeTyping X) (concExtra X) Xs ed).symm μ tw hw c
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀, (𝐔).labelsToMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed) μ₀ =
      labEq (toMirrors_plusBandX X (routeTyping X) (concExtra X) Xs ed).symm μ :=
    Expr.labelsMap_surjective (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx
      (𝐔).output_embedIdx (plusBandX X (routeTyping X) (concExtra X) Xs ed) _
  have h2 := plusDir_spec X Cf finite N ρ (plusBandX X (routeTyping X) (concExtra X) Xs ed) μ₀ (Nat.zero_le N) tw hw
    hl c
  rw [hμ₀] at h2
  exact Set.mem_of_eq_of_mem (congrArg (lineDir 𝐊𝐤) h) h2

/-! ## The directions met by the fold over the letters of a band -/

section Branch

variable (ep : Program (Input D) (List 𝐄𝐭) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (e₀ : 𝐄𝐭) {Ac : Type} [Fintype Ac]
  (dec : Ac → SymPlGH.Paper.StepsDiscs.BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)))
  (lettersP : Program ((Input D × ℕ) × List (Fin 𝐝)) (List Ac) 𝐐𝐁 (listBitEncoding (finTypeBits Ac)))
  {nR nP r' : ℕ} (hD : nR * nP ≤ r') (hP : 0 < nP) (hR : 0 < nR) (dirs : Fin nR → (𝐌).PRow) (tops : Fin nP → 𝐏)
  (sR : 𝐎) {Cls : Type} [Fintype Cls] (hrC : Fintype.card Cls * (nR * nP) ^ (nR * nP) ≤ r') (clOf : 𝐎 → Cls)

/-- The labels of the letters of a band read off labels of its expansion read with mirrors (`bandStageData`). -/
local notation "𝐒𝐃" => fun Xs ed ρ tRr μ => bandStageData (laws := plusTD_laws X (routeTyping X) (concExtra X))
  (mat := 𝐦) (A := 𝐀) (𝐓𝐋𝐔) (𝐚𝐜𝐭) (𝐫𝐝) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ρ tRr (plusBandLab Xs ed μ)

set_option maxHeartbeats 1600000 in
/-- **The maps of the fold at the data of the letters of a band are the maps `Ω` of the letters** (`bandStages`):
when the codes printed by `lettersP`, read with the top label `tops g`, are the data of the letters of the band at the
labels of its gates read off labels `μ` of the expansion of the wrap (`bandStageData`). -/
theorem plusWrapWB_threadMaps_band (q : (Input D × ℕ) × List (Fin 𝐝)) (g : Fin nP) (Xs : List Letter)
    {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs ed))) (tL tRr : TSel (𝐫𝐝))
    (hlet : (lettersP.run q).map (fun a => plusWrapLetterDT X dec tops a g) =
      bandLetterData vd Xs tL tRr ((𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ)) :
    threadMaps (plusWrapLetterNext X dec) (fun a st => plusWrapLetterMapT X dec tops a st g) (lettersP.run q)
        ((plusWrapStationP X ep e₀).run q) =
      bandStages (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ((plusWrapStationP X ep e₀).run q).1
        tL tRr ((plusWrapStationP X ep e₀).run q).2 (plusBandLab Xs ed μ) := by
  refine (threadMaps_map (fun a => plusWrapLetterDT X dec tops a g)
      (SymPlGH.Paper.StepsDiscs.bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂))
      (SymPlGH.Paper.StepsDiscs.bandLetterMap (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)) _ _).trans ?_
  rw [hlet]
  exact (bandMapsOf_eq_threadMaps _ _ _ _ _ Xs _ tL tRr _ _).symm.trans (bandMapsOf_stageData _ _ Xs _ tL tRr _ _)

set_option maxHeartbeats 3200000 in
/-- **The directions met by the fold over the letters of a band are among the directions** (the premise `hclose` of
`plusWrapWB_hact`): at labels `μ` of the expansion of the wrap by the band `Xs` around `ed`, consistent at the right
lift of the entry, the letters of the front `tL, tX, tRr` being lines and the matchings of the right letters defined
from the station of the entry, when the codes printed by `lettersP` read at every top part with the top `ki` are the
data of the letters (`bandStageData`) and `vi` is the value of the wrapped disc, the steps of every code of a
direction of `vi` along every tail of the letters are among any directions `dirs` containing the directions of the
expansion `plusDir N`. -/
theorem plusWrapWB_hclose (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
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
    (hlet : ∀ e : Fin (nR * nP), plusCodeTop hP tops (Fin.castLE hD e) = ki →
      (lettersP.run q).map (fun a => plusWrapLetterDT X dec tops a e.modNat) =
        bandLetterData vd Xs tL tRr ((𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ)) :
    ∀ e : Fin (nR * nP), (∃ a : 𝐊𝐤, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki → ∀ j < (lettersP.run q).length,
        dirSteps 𝐊𝐤 ((threadMaps (plusWrapLetterNext X dec) (fun a st => plusWrapLetterMapT X dec tops a st e.modNat)
          (lettersP.run q) ((plusWrapStationP X ep e₀).run q)).drop j)
          (plusCodeDir hP hR dirs (Fin.castLE hD e)) ∈ Set.range dirs := by
  intro e ⟨a, ha, hva⟩ hte j hj
  have hmaps := plusWrapWB_threadMaps_band X ep e₀ dec lettersP tops q e.modNat Xs ed μ tL tRr (hlet e hte)
  have hj' : j < (bandStages (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) ((𝐔).toMirrors ed) Xs
      ((plusWrapStationP X ep e₀).run q).1 tL tRr ((plusWrapStationP X ep e₀).run q).2
      (plusBandLab Xs ed μ)).length := by
    rw [← hmaps, threadMaps_length]
    exact hj
  rw [hmaps]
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

/-- **The map of the branch of the wraps has the hypothesis `hact` at a band** (Rule 2 along a band, Lemma 14.51), the
directions being arbitrary vectors: as `plusWrapWB_hact`, with the band nonempty in place of the directions being the
fixed vectors of their lines. -/
theorem plusWrapWB_hact_ne (q : (Input D × ℕ) × List (Fin 𝐝))
    (Xs : List Letter) (vd : List (Fin (𝐔).letters)) (tL tRr : TSel (𝐫𝐝))
    (ps : List (Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (SymPlGH.Paper.StepsDiscs.bandG ((𝐑𝐂) x)) × 𝐏))
    (vw vi : (𝐌).PRow) (kw ki : 𝐏)
    (hlet : ∀ e : Fin (nR * nP), plusCodeTop hP tops (Fin.castLE hD e) = ki →
      (lettersP.run q).map (fun a => plusWrapLetterDT X dec tops a e.modNat) =
        SymPlGH.Paper.StepsDiscs.bandLetterData vd Xs tL tRr ps)
    (hne : Xs ≠ []) (hL : tL.length = Xs.length) (hRr : tRr.length = Xs.length) (hps : ps.length = Xs.length)
    (hΩ : ∃ c : 𝐊𝐤, c ≠ 0 ∧ vw = c • SymPlGH.Paper.StepsDiscs.bandComp (SymPlGH.Paper.StepsDiscs.bandMapsOf
          (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫)
          (𝐑𝐂) (w := vd) Xs ((plusWrapStationP X ep e₀).run q).1 tL tRr ((plusWrapStationP X ep e₀).run q).2 ps) vi)
    (hvw : vw ≠ 0) (hk : kw = ki)
    (hclose : ∀ e : Fin (nR * nP), (∃ a : 𝐊𝐤, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki → ∀ j < (lettersP.run q).length,
        dirSteps 𝐊𝐤 ((threadMaps (plusWrapLetterNext X dec) (fun a st => plusWrapLetterMapT X dec tops a st e.modNat)
          (lettersP.run q) ((plusWrapStationP X ep e₀).run q)).drop j)
          (plusCodeDir hP hR dirs (Fin.castLE hD e)) ∈ Set.range dirs) :
    ∀ e : Fin (nR * nP), (∃ a : 𝐊𝐤, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki →
      (∃ b : 𝐊𝐤, b ≠ 0 ∧ vw = b • plusCodeDir hP hR dirs (Fin.castLE hD
          (threadRun (plusWrapLetterNext X dec) (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapT X dec tops))
            (lettersP.run q) ((plusWrapStationP X ep e₀).run q) e))) ∧
        plusCodeTop hP tops (Fin.castLE hD
          (threadRun (plusWrapLetterNext X dec) (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapT X dec tops))
            (lettersP.run q) ((plusWrapStationP X ep e₀).run q) e)) = kw := by
  intro e he hte
  have hl : lettersP.run q ≠ [] := by
    intro h0
    have h1 := congrArg List.length (hlet e hte)
    rw [h0, List.map_nil, List.length_nil, bandLetterData_length Xs tL tRr ps hL hRr hps] at h1
    exact hne (List.eq_nil_of_length_eq_zero h1.symm)
  exact plusWrap_hact_of_foldT_ne hD hP hR dirs tops (plusWrapLetterMapT X dec tops) (lettersP.run q) hl _ vw vi kw ki
    hvw hk
    (fun e' hte' => by
      rw [(plusWrapWB_band X ep e₀ dec lettersP tops q e'.modNat Xs vd tL tRr ps (hlet e' hte') hne hL hRr hps).2]
      exact hΩ)
    hclose e he hte

set_option maxHeartbeats 3200000 in
/-- **The map of the branch of the wraps has the hypothesis `hact` at a wrap by a band** (Rule 2 along a band,
Lemma 14.51, with Lemma 14.56): at labels `μ` of the expansion of the wrap by the band `Xs` around `ed`, consistent at
the right lift of the entry, the letters of the front being lines and the matchings of the right letters defined
from the station of the entry, when the codes printed by `lettersP` read at every top part with the top `ki` are the
data of the letters (`bandStageData`), `vi` is the value of the wrapped disc, the value `vw` of the wrap is a nonzero
multiple of the composite of the maps of the letters at `vi` and does not vanish, and `kw = ki`, the map of the choice
carries the direction and the top of the wrapped disc to those of the wrap, at any directions `dirs` containing the
directions of the expansion `plusDir N`. -/
theorem plusWrapWB_hact_band (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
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
    (hlet : ∀ e : Fin (nR * nP), plusCodeTop hP tops (Fin.castLE hD e) = ki →
      (lettersP.run q).map (fun a => plusWrapLetterDT X dec tops a e.modNat) =
        bandLetterData vd Xs tL tRr ((𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ))
    (hΩ : ∃ c : 𝐊𝐤, c ≠ 0 ∧ vw = c • SymPlGH.Paper.StepsDiscs.bandComp (SymPlGH.Paper.StepsDiscs.bandMapsOf
          (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (w := vd) Xs ((plusWrapStationP X ep e₀).run q).1 tL tRr
          ((plusWrapStationP X ep e₀).run q).2 ((𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ)) vi)
    (hvw : vw ≠ 0) (hk : kw = ki) :
    ∀ e : Fin (nR * nP), (∃ a : 𝐊𝐤, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki →
      (∃ b : 𝐊𝐤, b ≠ 0 ∧ vw = b • plusCodeDir hP hR dirs (Fin.castLE hD
          (threadRun (plusWrapLetterNext X dec) (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapT X dec tops))
            (lettersP.run q) ((plusWrapStationP X ep e₀).run q) e))) ∧
        plusCodeTop hP tops (Fin.castLE hD
          (threadRun (plusWrapLetterNext X dec) (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapT X dec tops))
            (lettersP.run q) ((plusWrapStationP X ep e₀).run q) e)) = kw := by
  have hLl : tL.length = Xs.length := by
    simpa [TSel.letters, bandLeftW] using congrArg List.length htL
  have hRl : tRr.length = Xs.length := by
    simpa [TSel.letters] using congrArg List.length htR
  exact plusWrapWB_hact_ne X ep e₀ dec lettersP hD hP hR dirs tops q Xs vd tL tRr _ vw vi kw ki hlet hne hLl hRl
    (bandStageData_length _ _ Xs _ tRr _ hRl) hΩ hvw hk
    (plusWrapWB_hclose X ep e₀ dec lettersP hD hP hR dirs tops Cf finite N hdir q Xs hne ed μ tL tX tRr htL htR htX hc
      hl hch vi hvi ki hlet)

end Branch

end SymPlGH.Paper.Section14Record
