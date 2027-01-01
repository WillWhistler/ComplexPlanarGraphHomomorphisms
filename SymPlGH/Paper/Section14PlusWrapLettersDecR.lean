module

public import SymPlGH.Paper.Section14PlusWrapLettersDec
public import SymPlGH.Paper.Section14PlusWrapBandRule2

/-!
# Lemma 14.36 at the table of `D⁺`: the letters of a band decoded from the right end numbers

At every letter of a band the number of the left end is determined by the number of the right end (Lemma 14.51,
`PlusBandSlots`): moved back by the top label of the regrouped inner disc, acting on the readers of the typed left
letter at its lift, it is the number of the right end. So the number of the left end is the number of the right end
moved by the top label (`bandLeftOf`, `bandLeftOf_eq_of_diag`), the lift being read off the right lift of the state at
the letter and the lift of the front word of the inner disc (`BandLeftOK`, `bandLeftOK_of_plusBandSlots`).

The data of a letter read off a tuple therefore carry only the number of the right end (`PlusWrapRawR`); they are
decoded at the state of the fold and the top label of the code (`plusWrapDecR`). Where they match the data of the
letters of a band (`PlusWrapRawR.Matches`), the fold over them has the maps `Ω` of the letters of the band
(`plusWrapWB_threadMaps_rawR`), the state at the inside is the right lift and the station of the wrapped disc
(`plusWrapWB_next_rawR`), and the branch of the wraps has the hypothesis `hact` (`plusWrapWB_hact_rawR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

section Left

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The number of the left end of a letter from the number `t` of its right end, at the lift `l` of the left
letter**: the number `t` moved by the top label `k` of the regrouped inner disc, on the readers of the typed left letter
`a` at `l`; `t` itself if it is no number of `a`. -/
def bandLeftAt (k : R.Perms) (a : Fin n) (l : H) (t : Σ b : Fin n, Fin (readers b)) : Σ b : Fin n, Fin (readers b) :=
  if h : t.2.val < readers a then
    ⟨a, finCongr (hreaders l a) (R.readerAct k (T.lo l a) (finCongr (hreaders l a).symm ⟨t.2.val, h⟩))⟩
  else t

/-- **The number of the left end of a letter from the number `t` of its right end** (`bandLeftAt` at the lift of the
left letter past the front word `V` of the inner disc and the right letter, at the right lift `ρ`). -/
def bandLeftOf (k : R.Perms) (a : Fin n) (V : List (Fin n)) (ρ : H) (t : Σ b : Fin n, Fin (readers b)) :
    Σ b : Fin n, Fin (readers b) :=
  bandLeftAt T readers hreaders k a (leftLift T.σ [a] (leftLift T.σ (V ++ [t.1]) ρ)) t

variable {T readers hreaders}

/-- The number of the left end reads the front word of the inner disc only through its lift. -/
theorem bandLeftOf_congr (k : R.Perms) (a : Fin n) {V V' : List (Fin n)} (hV : wordPerm T.σ V = wordPerm T.σ V')
    (ρ : H) (t : Σ b : Fin n, Fin (readers b)) :
    bandLeftOf T readers hreaders k a V ρ t = bandLeftOf T readers hreaders k a V' ρ t := by
  have e : leftLift T.σ (V ++ [t.1]) ρ = leftLift T.σ (V' ++ [t.1]) ρ := by
    simp only [leftLift, wordPerm_append, hV]
  unfold bandLeftOf
  rw [e]

/-- **The number of the left end is the number of the right end moved by the top label**, at the lift `l` of the left
letter: when the number `i` of the left end moved back by `k` is the number of the right end `t`. -/
theorem bandLeftAt_eq_of_diag (k : R.Perms) (a : Fin n) (l : H) (i : Fin (readers a))
    (t : Σ b : Fin n, Fin (readers b))
    (h : (R.readerAct k⁻¹ (T.lo l a) (finCongr (hreaders l a).symm i)).val = t.2.val) :
    (⟨a, i⟩ : Σ b : Fin n, Fin (readers b)) = bandLeftAt T readers hreaders k a l t := by
  have hlt : t.2.val < readers a := by
    have h1 := Fin.isLt (R.readerAct k⁻¹ (T.lo l a) (finCongr (hreaders l a).symm i))
    have h2 := hreaders l a
    omega
  unfold bandLeftAt
  split_ifs
  refine Sigma.ext rfl (heq_of_eq ?_)
  have e : (finCongr (hreaders l a).symm ⟨t.2.val, hlt⟩) =
      R.readerAct k⁻¹ (T.lo l a) (finCongr (hreaders l a).symm i) :=
    Fin.ext (by rw [h]; rfl)
  rw [e, ← RecordDatum.readerAct_mul, mul_inv_cancel, RecordDatum.readerAct_one]
  exact Fin.ext rfl

/-- **The number of the left end is the number of the right end moved by the top label** (Lemma 14.51): when the
number `i` of the left end moved back by `k` is the number of the right end `t`. -/
theorem bandLeftOf_eq_of_diag (k : R.Perms) (a : Fin n) (V : List (Fin n)) (ρ : H) (i : Fin (readers a))
    (t : Σ b : Fin n, Fin (readers b))
    (h : (R.readerAct k⁻¹ (T.lo (leftLift T.σ [a] (leftLift T.σ (V ++ [t.1]) ρ)) a)
      (finCongr (hreaders (leftLift T.σ [a] (leftLift T.σ (V ++ [t.1]) ρ)) a).symm i)).val = t.2.val) :
    (⟨a, i⟩ : Σ b : Fin n, Fin (readers b)) = bandLeftOf T readers hreaders k a V ρ t :=
  bandLeftAt_eq_of_diag k a _ i t h

variable (T readers hreaders) {S : CouponSignature n} {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])

/-- **The numbers of the left ends of the data of letters are those of the right ends moved by the top labels**, from
the outside in, at the right lifts of the letters (starting at `ρ`, moved past the right letter at each letter). -/
def BandLeftOK : List (BandLetterD (R := R) readers rc) → H → Prop
  | [], _ => True
  | d :: ds, ρ => d.2.1 = bandLeftOf T readers hreaders d.1.2.2 (fa d.1.1) d.2.2.2 ρ d.2.2.1 ∧
      BandLeftOK ds (leftLift T.σ [d.2.2.1.1] ρ)

end Left

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

section Slots

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐟𝐚" => plusLo X R ex
local notation "𝐟𝐛" => fun x => plusLo X R ex (dualLetter x)
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐁" => bandX (fa := plusLo X R ex) (fb := fun x => plusLo X R ex (dualLetter x)) (plusBandRC X R ex)

set_option maxHeartbeats 4000000 in
/-- **At the slots of a band the numbers of the left ends of its letters are those of the right ends moved by the top
labels of the regrouped inner discs** (Lemma 14.51): the data of the letters of the band (`bandLetterData` at the
numbers `fL`, `fR` and the discrete data `bandStageData`) have `BandLeftOK` from the right lift of the band. -/
theorem bandLeftOK_of_plusBandSlots {w : List (Fin (plusRD X R ex).letters)}
    (Y : Expr (plusRD X R ex).withMirrors.signature [] w) :
    ∀ (Xs : List Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (fL fR : ℕ → ∀ a, Fin ((𝐫𝐝) a))
      (c : Fin (plusML X R ex).blocks) (μ : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (𝐁 Xs Y)),
      PlusBandSlots X R ex Y Xs ρ fL fR c μ →
      BandLeftOK (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (plusBandRC X R ex)
        (bandLetterData w Xs (frontOfNums (bandLeftW (𝐟𝐚) Xs) fL) (frontOfNums (Xs.map 𝐟𝐛) fR)
          (bandStageData (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (𝐓𝐋𝐔) (plusAct X R ex)
            (𝐫𝐝) (plusBandRC X R ex) Y Xs ρ (frontOfNums (Xs.map 𝐟𝐛) fR) μ)) ρ
  | [], _, _, _, _, _, _ => trivial
  | [x], ρ, fL, fR, c, μ, h => by
      refine ⟨?_, trivial⟩
      exact bandLeftOf_eq_of_diag _ _ _ _ _ _ h.2.1
  | x :: x' :: Xs, ρ, fL, fR, c, μ, h => by
      refine ⟨?_, ?_⟩
      · exact bandLeftOf_eq_of_diag _ _ _ _ _ _ h.2.1
      · exact bandLeftOK_of_plusBandSlots Y (x' :: Xs) _ _ _ _ _ h.2.2.2.2

end Slots

open SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.MovingNames SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation
  SymPlGH.Problem.CaiChen SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record (TSel)

section Raw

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

/-! ## The data of a letter with the number of its right end -/

/-- **The data of a letter of a band read off a tuple, with the number of its right end only**: an old letter, the
labels of the gate of its read cup, the number of its right end and the lift `wordPerm σ V` of the front word `V` of
the inner disc at the letter. The number of the left end is read off these at the state of the fold
(`plusWrapDecR`). -/
abbrev PlusWrapRawR : Type :=
  Σ a : PlusOldLetter X, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) a.letter)) × PlusEndNum X ×
    Equiv.Perm (ClassVariant D DL DR C)

/-- The data of a letter with the number of its right end are finitely many. -/
noncomputable instance plusWrapRawRFintype : Fintype (PlusWrapRawR X) := by
  haveI : ∀ a : PlusOldLetter X, Fintype (Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) a.letter))) :=
    fun a => Expr.labelsFintype _ _
  unfold PlusWrapRawR
  infer_instance

/-- **The data read off a tuple match the datum of a letter of a band** (`BandLetterD`): the same letter and labels of
the gate, the same number of the right end, and the lift of the front word of the inner disc; neither the number of the
left end nor the top label of the regrouped inner disc is read. -/
def PlusWrapRawR.Matches (r : PlusWrapRawR X)
    (d : BandLetterD (R := plusTDatum X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐑𝐂)) : Prop :=
  (⟨r.1.letter, r.2.1⟩ : Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) x))) = ⟨d.1.1, d.1.2.1⟩ ∧
    r.2.2.1 = d.2.2.1 ∧ r.2.2.2 = wordPerm (𝐓𝐋𝐔).σ d.2.2.2

/-- **The datum of a letter decoded from the data read off a tuple at the right lift `ρ` of the state and the top label
`k`**: the letter, the labels of its gate and the top label `k`, the number of the left end read off the number of the
right end (`bandLeftOf`), the number of the right end and a word of the lift read. -/
def plusWrapDecR (k : 𝐏) (r : PlusWrapRawR X) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂) :=
  (⟨r.1.letter, r.2.1, k⟩,
    bandLeftOf (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) k (𝐥𝐨 r.1.letter) (bandCanonWord (𝐓𝐋𝐔).σ r.2.2.2) ρ r.2.2.1,
    r.2.2.1, bandCanonWord (𝐓𝐋𝐔).σ r.2.2.2)

/-- **The state moved by a letter read off a tuple**: the right lift past the number of its right end, the station
reached through the matching of its dual letter (`bandLetterNext`; the top label and the left end are not read). -/
abbrev plusWrapLetterNextR (r : PlusWrapRawR X) (st : 𝐎) : 𝐎 :=
  bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (plusWrapDecR X 1 r st.1) st

/-- **The map `Ω` of a letter read off a tuple at its state and the top part `g`** (`bandLetterMap` at the datum
decoded at the right lift of the state with the top label `tops g`). -/
abbrev plusWrapLetterMapTR {nP : ℕ} (tops : Fin nP → 𝐏) (r : PlusWrapRawR X) (st : 𝐎) (g : Fin nP) :
    (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow :=
  bandLetterMap (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (plusWrapDecR X (tops g) r st.1) st

/-- The state moved by a letter read off a tuple is the state moved by the datum it matches. -/
theorem plusWrapLetterNextR_eq (r : PlusWrapRawR X) (d : BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂)) (hm : r.Matches X d) :
    plusWrapLetterNextR X r = bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) d := by
  funext st
  show bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (plusWrapDecR X 1 r st.1) st = _
  unfold bandLetterNext
  rw [show (plusWrapDecR X 1 r st.1).2.2.1 = d.2.2.1 from hm.2.1]

/-- **Data read off a tuple matching the datum of a letter decode, at its right lift and its top label, to a datum
agreeing with it up to the lift of the front word**, when the number of its left end is read off that of its right
end. -/
theorem plusWrapDecR_equiv (r : PlusWrapRawR X) (d : BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂)) (hm : r.Matches X d)
    (k : 𝐏) (htop : d.1.2.2 = k) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (hleft : d.2.1 = bandLeftOf (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) d.1.2.2 (𝐥𝐨 d.1.1) d.2.2.2 ρ d.2.2.1) :
    bandLetterEquiv (𝐓𝐋𝐔) (𝐫𝐝) (𝐑𝐂) (plusWrapDecR X k r ρ) d := by
  obtain ⟨⟨x, gl, top⟩, s, t, V⟩ := d
  obtain ⟨h1, h2, h4⟩ := hm
  dsimp only at h1 h2 h4 htop hleft
  obtain ⟨hx, hgl⟩ := Sigma.mk.inj_iff.mp h1
  subst hx htop h2 hleft
  have hgl' := eq_of_heq hgl
  subst hgl'
  have hV : wordPerm (𝐓𝐋𝐔).σ (bandCanonWord (𝐓𝐋𝐔).σ r.2.2.2) = wordPerm (𝐓𝐋𝐔).σ V := by
    rw [h4, wordPerm_canonWord]
  refine ⟨rfl, ?_, rfl, hV⟩
  exact bandLeftOf_congr (T := 𝐓𝐋𝐔) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫) _ _ hV _ _

/-- **The map of a letter read off a tuple at its state is the map of the datum it matches**, when the top label of the
datum is `tops g` and the number of its left end is read off that of its right end at the right lift of the state. -/
theorem plusWrapLetterMapTR_eq {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP) (r : PlusWrapRawR X)
    (d : BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂)) (hm : r.Matches X d) (htop : d.1.2.2 = tops g) (st : 𝐎)
    (hleft : d.2.1 = bandLeftOf (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) d.1.2.2 (𝐥𝐨 d.1.1) d.2.2.2 st.1 d.2.2.1) :
    plusWrapLetterMapTR X tops r st g = bandLetterMap (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) d st := by
  have e := plusWrapDecR_equiv X r d hm (tops g) htop st.1 hleft
  have e2 := bandLetterMap_congr (𝐌𝐋) (𝐦) (𝐀) (𝐡𝐫) e
  exact congrFun e2 st

set_option maxHeartbeats 1600000 in
/-- **The maps of the fold over the data read off a tuple are the maps of the letters they match**, when the top labels
of the regrouped inner discs are `tops g` and the numbers of the left ends are read off those of the right ends. -/
theorem threadMaps_rawR {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP) (l : List (PlusWrapRawR X))
    (ds : List (BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂))) (hraw : List.Forall₂ (PlusWrapRawR.Matches X) l ds)
    (htop : ∀ d ∈ ds, d.1.2.2 = tops g) (s : 𝐎) (hok : BandLeftOK (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) ds s.1) :
    threadMaps (plusWrapLetterNextR X) (fun a st => plusWrapLetterMapTR X tops a st g) l s =
      threadMaps (bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)) (bandLetterMap (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)) ds s := by
  have hn : ∀ (r : PlusWrapRawR X) (d : BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂)),
      (PlusWrapRawR.Matches X r d ∧ d.1.2.2 = tops g) →
        plusWrapLetterNextR X r = bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) d :=
    fun r d h => plusWrapLetterNextR_eq X r d h.1
  have hΩ : ∀ (r : PlusWrapRawR X) (d : BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂))
      (bs : List (BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂))) (st : 𝐎),
      (PlusWrapRawR.Matches X r d ∧ d.1.2.2 = tops g) → BandLeftOK (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (d :: bs) st.1 →
        plusWrapLetterMapTR X tops r st g = bandLetterMap (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) d st :=
    fun r d _ st h hq => plusWrapLetterMapTR_eq X tops g r d h.1 h.2 st hq.1
  have hQ : ∀ (d : BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂)) (bs : List (BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂))) (st : 𝐎),
      BandLeftOK (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (d :: bs) st.1 →
        BandLeftOK (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) bs (bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) d st).1 :=
    fun _ _ _ hq => hq.2
  have hf := forall₂_and_mem (P := fun d : BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂) => d.1.2.2 = tops g) hraw htop
  clear hraw htop
  induction hf generalizing s with
  | nil => rfl
  | @cons r d l' ds' h _ ih =>
      change plusWrapLetterMapTR X tops r s g ::
          threadMaps (plusWrapLetterNextR X) (fun a st => plusWrapLetterMapTR X tops a st g) l'
            (plusWrapLetterNextR X r s) =
        bandLetterMap (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) d s ::
          threadMaps (bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)) (bandLetterMap (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)) ds'
            (bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) d s)
      rw [hΩ r d ds' s h hok, hn r d h, ih _ (hQ d ds' s hok)]

/-- **The state at the inside of the fold over the data read off a tuple is the state at the inside of the data they
match.** -/
theorem threadNext_rawR :
    ∀ (l : List (PlusWrapRawR X)) (ds : List (BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂))),
      List.Forall₂ (PlusWrapRawR.Matches X) l ds → ∀ s : 𝐎,
      threadNext (plusWrapLetterNextR X) l s = threadNext (bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)) ds s :=
  threadNext_congr_rel (PlusWrapRawR.Matches X) _ _ (fun r d h => plusWrapLetterNextR_eq X r d h)

section Branch

variable (ep : Program (Input D) (List 𝐄𝐭) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (e₀ : 𝐄𝐭)
  (lettersP : Program ((Input D × ℕ) × List (Fin 𝐝)) (List (PlusWrapRawR X)) 𝐐𝐁
    (listBitEncoding (finTypeBits (PlusWrapRawR X))))
  {nR nP r' : ℕ} (hD : nR * nP ≤ r') (hP : 0 < nP) (hR : 0 < nR) (dirs : Fin nR → (𝐌).PRow) (tops : Fin nP → 𝐏)
  (sR : 𝐎) {Cls : Type} [Fintype Cls] (hrC : Fintype.card Cls * (nR * nP) ^ (nR * nP) ≤ r') (clOf : 𝐎 → Cls)

/-- **The branch of the wraps of the choice of the fold at the data with the right end numbers** (tag `2`): the fold
over the data of the letters of the band printed by `lettersP`, decoded at the state of the fold (`plusWrapDecR`), from
the station of the entry, with the step of the codes of the directions under the maps of the letters at the top part of
the code; the choice is the class `clOf` of the state at the inside and the run of the steps. -/
def plusWrapWBR : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r') 𝐐𝐁 (finBitEncoding r') :=
  plusWrapFoldChooseP (plusWrapLetterNextR X) (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapTR X tops))
    lettersP (plusWrapStationP X ep e₀) sR hrC clOf

/-- **The branch of the wraps at the data with the right end numbers prints the choice `(H, f)`**. -/
theorem plusWrapWBR_run (q : (Input D × ℕ) × List (Fin 𝐝)) :
    (plusWrapWBR X ep e₀ lettersP dirs tops sR hrC clOf).run q =
      plusWrapChoiceOf hrC (clOf <| threadNext (plusWrapLetterNextR X) (lettersP.run q)
          ((plusWrapStationP X ep e₀).run q))
        (threadRun (plusWrapLetterNextR X) (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapTR X tops))
          (lettersP.run q) ((plusWrapStationP X ep e₀).run q)) :=
  plusWrapFoldChooseP_run _ _ lettersP _ sR hrC clOf q

set_option maxHeartbeats 1600000 in
/-- **The maps of the fold over the data read off a tuple are the maps of the letters of the band** they match, when
the top labels of the regrouped inner discs are `tops g` and the numbers of the left ends are read off those of the
right ends from the right lift of the state (`BandLeftOK`). -/
theorem plusWrapWB_threadMaps_rawR (q : (Input D × ℕ) × List (Fin 𝐝)) (g : Fin nP) (vd : List (Fin (𝐔).letters))
    (Xs : List Letter) (tL tRr : TSel (𝐫𝐝))
    (ps : List (Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) x)) × 𝐏))
    (hraw : List.Forall₂ (PlusWrapRawR.Matches X) (lettersP.run q) (bandLetterData vd Xs tL tRr ps))
    (htop : ∀ p ∈ ps, p.2.2 = tops g) (s : 𝐎)
    (hleft : BandLeftOK (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (bandLetterData vd Xs tL tRr ps) s.1) :
    threadMaps (plusWrapLetterNextR X) (fun a st => plusWrapLetterMapTR X tops a st g) (lettersP.run q) s =
      threadMaps (bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)) (bandLetterMap (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂))
        (bandLetterData vd Xs tL tRr ps) s :=
  threadMaps_rawR X tops g _ _ hraw (fun d hd => htop _ (bandLetterData_fst_mem Xs tL tRr ps d hd)) s hleft

set_option maxHeartbeats 1600000 in
/-- **The state at the inside of the fold over the data read off a tuple is the right lift and the station of the
wrapped disc**, when they match the data of the letters of a band. -/
theorem plusWrapWB_next_rawR (q : (Input D × ℕ) × List (Fin 𝐝)) (vd : List (Fin (𝐔).letters))
    (Xs : List Letter) (tL tRr : TSel (𝐫𝐝))
    (ps : List (Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) x)) × 𝐏))
    (hraw : List.Forall₂ (PlusWrapRawR.Matches X) (lettersP.run q) (bandLetterData vd Xs tL tRr ps))
    (hne : Xs ≠ []) (hL : tL.length = Xs.length) (hRr : tRr.length = Xs.length) (hps : ps.length = Xs.length)
    (s : 𝐎) :
    threadNext (plusWrapLetterNextR X) (lettersP.run q) s =
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) tRr s.1, bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) tRr s.1 s.2) :=
  (threadNext_rawR X _ _ hraw s).trans (threadNext_bandLetterData _ _ Xs s.1 tL tRr s.2 ps hne hL hRr hps)

/-- The labels of the letters of a band read off labels of its expansion read with mirrors (`bandStageData`). -/
local notation "𝐒𝐃" => fun Xs ed ρ tRr μ => bandStageData (laws := plusTD_laws X (routeTyping X) (concExtra X))
  (mat := 𝐦) (A := 𝐀) (𝐓𝐋𝐔) (𝐚𝐜𝐭) (𝐫𝐝) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ρ tRr (plusBandLab Xs ed μ)

set_option maxHeartbeats 3200000 in
/-- **The directions met by the fold over the data with the right end numbers are among the directions, from the maps
of the fold** (as `plusWrapWB_hclose_of_maps`). -/
theorem plusWrapWB_hclose_of_mapsR (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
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
      threadMaps (plusWrapLetterNextR X)
          (fun a st => plusWrapLetterMapTR X tops a st e.modNat) (lettersP.run q)
          ((plusWrapStationP X ep e₀).run q) =
        bandStages (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ((plusWrapStationP X ep e₀).run q).1
          tL tRr ((plusWrapStationP X ep e₀).run q).2 (plusBandLab Xs ed μ)) :
    ∀ e : Fin (nR * nP), (∃ a : 𝐊𝐤, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki → ∀ j < (lettersP.run q).length,
        dirSteps 𝐊𝐤 ((threadMaps (plusWrapLetterNextR X)
          (fun a st => plusWrapLetterMapTR X tops a st e.modNat)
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
/-- **The map of the branch of the wraps has the hypothesis `hact` at the data with the right end numbers** (Rule 2
along a band, Lemma 14.51, with Lemma 14.56): as `plusWrapWB_hact_raw`, with the letters printed by `lettersP` carrying
only the numbers of the right ends, decoded at the state of the fold (`plusWrapDecR`), where they match the data of the
letters of the band (`PlusWrapRawR.Matches`), the top labels of the regrouped inner discs are `ki`, and the numbers of
the left ends are those of the right ends moved by the top labels (`BandLeftOK`, from `PlusBandSlots` by
`bandLeftOK_of_plusBandSlots`). -/
theorem plusWrapWB_hact_rawR (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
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
    (hraw : List.Forall₂ (PlusWrapRawR.Matches X) (lettersP.run q)
      (bandLetterData vd Xs tL tRr ((𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ)))
    (htop : ∀ p ∈ (𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ, p.2.2 = ki)
    (hleft : BandLeftOK (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)
      (bandLetterData vd Xs tL tRr ((𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ))
      ((plusWrapStationP X ep e₀).run q).1)
    (hΩ : ∃ c : 𝐊𝐤, c ≠ 0 ∧ vw = c • bandComp (bandMapsOf
          (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (w := vd) Xs ((plusWrapStationP X ep e₀).run q).1 tL tRr
          ((plusWrapStationP X ep e₀).run q).2 ((𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ)) vi)
    (hvw : vw ≠ 0) (hk : kw = ki) :
    ∀ e : Fin (nR * nP), (∃ a : 𝐊𝐤, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki →
      (∃ b : 𝐊𝐤, b ≠ 0 ∧ vw = b • plusCodeDir hP hR dirs (Fin.castLE hD
          (threadRun (plusWrapLetterNextR X)
            (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapTR X tops))
            (lettersP.run q) ((plusWrapStationP X ep e₀).run q) e))) ∧
        plusCodeTop hP tops (Fin.castLE hD
          (threadRun (plusWrapLetterNextR X)
            (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapTR X tops))
            (lettersP.run q) ((plusWrapStationP X ep e₀).run q) e)) = kw := by
  have hLl : tL.length = Xs.length := by
    simpa [TSel.letters, bandLeftW] using congrArg List.length htL
  have hRl : tRr.length = Xs.length := by
    simpa [TSel.letters] using congrArg List.length htR
  have hps := bandStageData_length (laws := plusTD_laws X (routeTyping X) (concExtra X)) (mat := 𝐦) (A := 𝐀)
    (T := 𝐓𝐋𝐔) (act := 𝐚𝐜𝐭) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ((plusWrapStationP X ep e₀).run q).1 tRr
    (plusBandLab Xs ed μ) hRl
  have hB : ∀ e : Fin (nR * nP), plusCodeTop hP tops (Fin.castLE hD e) = ki →
      threadMaps (plusWrapLetterNextR X)
          (fun a st => plusWrapLetterMapTR X tops a st e.modNat) (lettersP.run q)
          ((plusWrapStationP X ep e₀).run q) =
        bandMapsOf (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (w := vd) Xs ((plusWrapStationP X ep e₀).run q).1 tL tRr
          ((plusWrapStationP X ep e₀).run q).2 ((𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ) := by
    intro e hte
    have htop' : ∀ p ∈ (𝐒𝐃) Xs ed ((plusWrapStationP X ep e₀).run q).1 tRr μ, p.2.2 = tops e.modNat := by
      rw [← plusCodeTop_castLE hD hP tops e, hte]
      exact htop
    exact (plusWrapWB_threadMaps_rawR X lettersP tops q e.modNat vd Xs tL tRr _ hraw htop' _ hleft).trans
      (bandMapsOf_eq_threadMaps _ _ _ _ _ Xs _ tL tRr _ _).symm
  intro e he hte
  have hlne : lettersP.run q ≠ [] := by
    intro h0
    have h1 := hraw.length_eq
    rw [h0, List.length_nil, bandLetterData_length Xs tL tRr _ hLl hRl hps] at h1
    exact hne (List.eq_nil_of_length_eq_zero h1.symm)
  exact plusWrap_hact_of_foldT_ne hD hP hR dirs tops (plusWrapLetterMapTR X tops) (lettersP.run q)
    hlne _ vw vi kw ki hvw hk
    (fun e' hte' => by rw [hB e' hte']; exact hΩ)
    (plusWrapWB_hclose_of_mapsR X ep e₀ lettersP hD hP hR dirs tops Cf finite N hdir q Xs hne ed μ tL tX tRr htL htR
      htX hc hl hch vi hvi ki (fun e' hte' => (hB e' hte').trans (bandMapsOf_stageData _ _ Xs _ tL tRr _ _)))
    e he hte

end Branch

end Raw

end SymPlGH.Paper.Section14Record
