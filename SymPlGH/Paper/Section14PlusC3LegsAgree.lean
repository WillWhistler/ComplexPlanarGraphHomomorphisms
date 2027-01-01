module

public import SymPlGH.Paper.Section14PlusC3FrontNums
public import SymPlGH.Paper.Section14Rule3Lemma
public import SymPlGH.Paper.Section14PlusDiscFrontVarsCaps
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3RotatePlus

/-!
# The legs of the cap of a pairing agree where its readers read the same labels (Lemma 14.52, proof of Lemma 14.36)

The constant of the cap of a pairing does not vanish when the two legs of every letter of its bend word carry the same
number (`LegsAgree`). The numbers of the legs are read off the labelling of the root at the coordinates of the readers
of the cap; where the numbers at mirrored coordinates agree they pair up (`pairedVals_of_mirror`) and the legs agree
(`legsAgree_of_readAt_mirror`). At the root of `D⁺` the number at a reader coordinate of the letter `a` is the slot of
`a` decoded from the label prescribed there, and a letter and its dual have the same readers; so the legs agree where the
labels prescribed at mirrored coordinates of the cap are equal (`plus_legsAgree_of_pres`), in particular at the pairing
of a closing (`plusClose_legsAgree_of_pres`) and of a rotation (`plusRotate_legsAgree_of_pres`), and where the names of
the runs there are equal (`plus_legsAgree_of_hid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Mirrored numbers pair up -/

section Generic

variable {n : ℕ}

/-- **Numbers that agree at mirrored positions pair up**: a list of `2|U|` numbers whose `k`-th and `(2|U|-1-k)`-th
members agree for every `k < |U|` pairs up along `U`. -/
theorem pairedVals_of_mirror : ∀ (U : List (Fin n)) (l : List ℕ), l.length = 2 * U.length →
    (∀ k < U.length, l[k]? = l[2 * U.length - 1 - k]?) → PairedVals U l
  | [], l, hl, _ => List.eq_nil_of_length_eq_zero (by simpa using hl)
  | _ :: U, [], hl, _ => by simp at hl
  | _ :: U, x :: rest, hl, hm => by
      have hr : rest.length = 2 * U.length + 1 := by simp at hl; omega
      have hne : rest ≠ [] := by
        intro h
        rw [h] at hr
        simp at hr
      have h0 := hm 0 (by simp)
      have hlast : rest.getLast hne = x := by
        rw [List.getLast_eq_getElem]
        have e : (x :: rest)[2 * (U.length + 1) - 1 - 0]? = rest[2 * U.length]? := by
          rw [show 2 * (U.length + 1) - 1 - 0 = 2 * U.length + 1 by omega]
          rfl
        simp only [List.length_cons] at h0
        rw [e, List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)] at h0
        have := (Option.some.inj h0).symm
        simpa [hr] using this
      refine ⟨x, rest.dropLast, ?_, pairedVals_of_mirror U rest.dropLast ?_ ?_⟩
      · rw [← hlast, List.dropLast_append_getLast hne]
      · rw [List.length_dropLast, hr]
        omega
      · intro k hk
        have h := hm (k + 1) (by simp; omega)
        simp only [List.length_cons, List.getElem?_cons_succ] at h
        rw [show 2 * (U.length + 1) - 1 - (k + 1) = (2 * U.length - 1 - k) + 1 by omega,
          List.getElem?_cons_succ] at h
        rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by omega),
          List.getElem?_take_of_lt (by omega)]
        exact h

end Generic

section Legs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {n : ℕ} {H : Type}
  [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The legs of a bend word agree where the numbers read at mirrored coordinates agree**: when the numbered word `tw`
is read by `vals` at `2|U|` coordinates `fv`, and the values at the `k`-th and `(2|U|-1-k)`-th coordinates agree for
every `k < |U|`, the two legs of every letter of the bend word of `U` carry the same number. -/
theorem legsAgree_of_readAt_mirror (ρ l : H) (U : List (Fin n)) (c : Fin M.blocks) (vals : ℕ → ℕ)
    (tw : TSel readers) (fv : List ℕ) (h : TSelReadAt vals tw fv) (hlen : fv.length = 2 * U.length)
    (hm : ∀ k < U.length, vals (fv.getD k 0) = vals (fv.getD (2 * U.length - 1 - k) 0)) :
    LegsAgree K ρ U (T.selWord readers hreaders tw l) c := by
  intro x hx
  refine legsAgree_of_pairedVals K U ρ _ c ?_ x hx
  rw [selWord_vals, h]
  refine pairedVals_of_mirror U _ (by rw [List.length_map, hlen]) fun k hk => ?_
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega)]
  have e := hm k hk
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
  simp only [Option.map_some, e]

/-- **The legs of the cap of a pairing agree where the numbers read at its mirrored coordinates agree**: when a front
is read at the coordinates of the pairing of its part `cap` of length `2|U|`, inserted after the first `k` coordinates
`fr` of the front of the pairing, the part of the front at the cap has agreeing legs. -/
theorem legsAgree_pairFront_mirror (ρ l : H) (U : List (Fin n)) (c : Fin M.blocks) (vals : ℕ → ℕ)
    (tw : TSel readers) (k : ℕ) (fr cs : List ℕ) (h : TSelReadAt vals tw (pairFront k fr cs)) (hk : k ≤ fr.length)
    (hlen : cs.length = 2 * U.length)
    (hm : ∀ j < U.length, vals (cs.getD j 0) = vals (cs.getD (2 * U.length - 1 - j) 0)) :
    LegsAgree K ρ U (T.selWord readers hreaders ((tw.drop k).take cs.length) l) c := by
  refine legsAgree_of_readAt_mirror K hreaders ρ l U c vals _ cs ?_ hlen hm
  unfold TSelReadAt at h ⊢
  rw [List.map_take, List.map_drop, h, ← List.map_drop, ← List.map_take]
  congr 1
  unfold pairFront
  rw [List.drop_append_of_le_length (by rw [List.length_take]; omega),
    List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.nil_append, List.take_left]

end Legs

/-! ## At the root of `D⁺` -/

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open Matrix SymPlGH.Paper.Section14RecordKit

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
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

/-- **A letter and its dual have the same readers** in the untyped datum of the expansion. -/
theorem plusC3_readerCount_dual (y : Letter) : (𝐫𝐝) (𝐥𝐨 y) = (𝐫𝐝) (𝐥𝐨 (dualLetter y)) := by
  have hd : 𝐥𝐨 (dualLetter y) = (𝐔).dual (𝐥𝐨 y) := 𝐡𝐝 y
  simp only
  rw [hd]
  exact congrArg (𝐔).slots ((plusCore X (routeTyping X) (concExtra X)).letterSort_dual (𝐥𝐨 y))

/-- **The mirrored letters of the word of a cap have the same readers**: the `k`-th and the `(2|w|-1-k)`-th letters of
`(w^∨ w)` read in the letters are a letter and its dual. -/
theorem plusCapWord_readerCount_mirror (w : Word) (k : ℕ) (hk : k < w.length) :
    (((WordNode.dualWord w ++ w).map 𝐥𝐨)[k]?).map (𝐫𝐝) =
      (((WordNode.dualWord w ++ w).map 𝐥𝐨)[2 * w.length - 1 - k]?).map (𝐫𝐝) := by
  have hdl : (WordNode.dualWord w).length = w.length := by simp [WordNode.dualWord]
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_append_left (by rw [hdl]; omega),
    List.getElem?_append_right (by rw [hdl]; omega), hdl,
    show 2 * w.length - 1 - k - w.length = w.length - 1 - k by omega]
  simp only [WordNode.dualWord, List.getElem?_map, List.getElem?_reverse (show k < w.length from hk)]
  rw [show w.length - 1 - k = w.length - 1 - k from rfl]
  cases w[w.length - 1 - k]? with
  | none => rfl
  | some y =>
      simp only [Option.map_some, Option.some.injEq]
      exact (plusC3_readerCount_dual X y).symm

variable (r₀ : Record) (t : PlusClosedText X Cp r₀) (hid : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (z : PlusTextTuple X r₀ t)

/-- **Values at two reader coordinates of letters with the same readers agree where the prescribed labels agree.** -/
theorem plus_valsAt_eq_of_pres {j j' : ℕ} {a a' : Fin (𝐔).letters}
    (hk : (Expr.kindIdx t.E).getD j 0 = a.succ) (hk' : (Expr.kindIdx t.E).getD j' 0 = a'.succ)
    (hrc : (𝐫𝐝) a = (𝐫𝐝) a')
    (hp : plusRootPres (runWs X Cp r₀) t.hE hid z j = plusRootPres (runWs X Cp r₀) t.hE hid z j') :
    valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE hid z) j =
      valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE hid z) j' := by
  rw [← plusPresNum_val X r₀ t hid z j a hk, ← plusPresNum_val X r₀ t hid z j' a' hk']
  unfold plusPresNum
  rw [hp]
  cases plusRootPres (runWs X Cp r₀) t.hE hid z j' with
  | none => rfl
  | some s =>
      simp only [Option.map_some, Option.getD_some, decSlot]
      simp only at hrc
      split_ifs with h1 h2 h2 <;> first | rfl | omega

/-- **The legs of a bend word agree at the root of `D⁺` where the labels prescribed at mirrored coordinates agree**:
when the numbered word `tw` is read off the labelling of the root at `2|U|` coordinates `fv` whose readers read the
letters `ls`, mirrored letters have the same readers and the labels prescribed at mirrored coordinates are equal, the
two legs of every letter of the bend word of `U` carry the same number. -/
theorem plus_legsAgree_of_pres {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : Equiv.Perm 𝐕 → Matrix (𝐓𝐃).Reg (𝐓𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐓𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐓𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : Equiv.Perm 𝐕) (U : List (Fin (𝐔).letters)) (c : Fin M.blocks)
    (tw : TSel (𝐫𝐝)) (fv : List ℕ) (ls : List (Fin (𝐔).letters))
    (h : TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE hid z)) tw fv) (hlen : fv.length = 2 * U.length)
    (hls : ls.length = fv.length)
    (hk : ∀ m (hm : m < ls.length), (Expr.kindIdx t.E).getD (fv.getD m 0) 0 = (ls[m]).succ)
    (hrc : ∀ k < U.length, (ls[k]?).map (𝐫𝐝) = (ls[2 * U.length - 1 - k]?).map (𝐫𝐝))
    (hp : ∀ k < U.length, plusRootPres (runWs X Cp r₀) t.hE hid z (fv.getD k 0) =
      plusRootPres (runWs X Cp r₀) t.hE hid z (fv.getD (2 * U.length - 1 - k) 0)) :
    LegsAgree K ρ U ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw l) c := by
  refine legsAgree_of_readAt_mirror K (𝐡𝐫) ρ l U c _ tw fv h hlen fun k hk' => ?_
  have h1 : k < ls.length := by omega
  have h2 : 2 * U.length - 1 - k < ls.length := by omega
  refine plus_valsAt_eq_of_pres X r₀ t hid z (hk k h1) (hk _ h2) ?_ (hp k hk')
  have e := hrc k hk'
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at e
  simpa using e

/-- **At a reader coordinate off the variables of the text the prescribed label is the name of the run.** -/
theorem plusRootPres_of_reader {j : ℕ} (hj : ¬ ∃ i : Fin t.ps.length, t.ps.get i = j) {x : Fin (𝐓𝐃).letters}
    (hx : (𝐓𝐋𝐔).kindAt 1 t.E j = .reader x) :
    plusRootPres (runWs X Cp r₀) t.hE hid z j = some (hid z j) := by
  unfold plusRootPres
  rw [dite_eq_right hj, ite_eq_left ⟨x, hx⟩]

/-- **The legs of a bend word agree at the root of `D⁺` where the names of the runs at mirrored coordinates agree**:
as `plus_legsAgree_of_pres`, at coordinates off the variables of the text whose kinds at the root lift are readers, the
names `hid z` at mirrored coordinates being equal. -/
theorem plus_legsAgree_of_hid {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : Equiv.Perm 𝐕 → Matrix (𝐓𝐃).Reg (𝐓𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐓𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐓𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : Equiv.Perm 𝐕) (U : List (Fin (𝐔).letters)) (c : Fin M.blocks)
    (tw : TSel (𝐫𝐝)) (fv : List ℕ) (ls : List (Fin (𝐔).letters))
    (h : TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE hid z)) tw fv) (hlen : fv.length = 2 * U.length)
    (hls : ls.length = fv.length)
    (hk : ∀ m (hm : m < ls.length), (Expr.kindIdx t.E).getD (fv.getD m 0) 0 = (ls[m]).succ)
    (hrc : ∀ k < U.length, (ls[k]?).map (𝐫𝐝) = (ls[2 * U.length - 1 - k]?).map (𝐫𝐝))
    (hvar : ∀ j ∈ fv, ¬ ∃ i : Fin t.ps.length, t.ps.get i = j)
    (hrd : ∀ j ∈ fv, ∃ x : Fin (𝐓𝐃).letters, (𝐓𝐋𝐔).kindAt 1 t.E j = .reader x)
    (hn : ∀ k < U.length, hid z (fv.getD k 0) = hid z (fv.getD (2 * U.length - 1 - k) 0)) :
    LegsAgree K ρ U ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw l) c := by
  refine plus_legsAgree_of_pres X r₀ t hid z K ρ l U c tw fv ls h hlen hls hk hrc fun k hk' => ?_
  have m1 : fv.getD k 0 ∈ fv := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have m2 : fv.getD (2 * U.length - 1 - k) 0 ∈ fv := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  obtain ⟨x1, hx1⟩ := hrd _ m1
  obtain ⟨x2, hx2⟩ := hrd _ m2
  rw [plusRootPres_of_reader X r₀ t hid z (hvar _ m1) hx1, plusRootPres_of_reader X r₀ t hid z (hvar _ m2) hx2,
    hn k hk']

/-- **The legs of the cap of the pairing of a closing agree where the labels prescribed at its mirrored coordinates
agree** (Lemma 14.52, the hypothesis of `c ≠ 0` at the pairing of a closing): a front read off the labelling of the root
at the coordinates of the pairing, the coordinates of the readers of the cap `w^∨ w` inserted after the first `|Lm|`
coordinates `fr`, has agreeing legs at its part at the cap, when the readers at the coordinates of the cap read its
letters and the labels prescribed at mirrored coordinates of the cap are equal. -/
theorem plusClose_legsAgree_of_pres {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : Equiv.Perm 𝐕 → Matrix (𝐓𝐃).Reg (𝐓𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐓𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐓𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : Equiv.Perm 𝐕) (c : Fin M.blocks)
    {p : List (Fin (𝐔).letters)} (Lm Rm : List (Fin (𝐔).letters)) (w : Word)
    (eD : Expr (𝐔).signature p (Lm ++ ((WordNode.dualWord w ++ w).map 𝐥𝐨 ++ Rm))) (o : ℕ)
    (tw : TSel (𝐫𝐝)) (fr : List ℕ)
    (h : TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE hid z)) tw
      (pairFront Lm.length fr (closeCoords (𝐔) 𝐥𝐨 Lm Rm w eD o)))
    (hfr : Lm.length ≤ fr.length)
    (hk : ∀ m (hm : m < ((WordNode.dualWord w ++ w).map 𝐥𝐨).length),
      (Expr.kindIdx t.E).getD ((closeCoords (𝐔) 𝐥𝐨 Lm Rm w eD o).getD m 0) 0 =
        (((WordNode.dualWord w ++ w).map 𝐥𝐨)[m]).succ)
    (hp : ∀ k < w.length, plusRootPres (runWs X Cp r₀) t.hE hid z ((closeCoords (𝐔) 𝐥𝐨 Lm Rm w eD o).getD k 0) =
      plusRootPres (runWs X Cp r₀) t.hE hid z ((closeCoords (𝐔) 𝐥𝐨 Lm Rm w eD o).getD (2 * w.length - 1 - k) 0)) :
    LegsAgree K ρ (w.map 𝐥𝐨).reverse ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
      ((tw.drop Lm.length).take ((WordNode.dualWord w ++ w).map 𝐥𝐨).length) l) c := by
  have hdl : (WordNode.dualWord w).length = w.length := by simp [WordNode.dualWord]
  have hcl : (closeCoords (𝐔) 𝐥𝐨 Lm Rm w eD o).length = ((WordNode.dualWord w ++ w).map 𝐥𝐨).length := by
    simp [closeCoords, length_readsSlots]
  have hcw : ((WordNode.dualWord w ++ w).map 𝐥𝐨).length = 2 * (w.map 𝐥𝐨).reverse.length := by
    simp [hdl]; omega
  rw [← hcl]
  refine legsAgree_pairFront_mirror K (𝐡𝐫) ρ l _ c _ tw Lm.length fr _ h hfr (by rw [hcl, hcw]) fun k hk' => ?_
  have hwl : (w.map 𝐥𝐨).reverse.length = w.length := by simp
  rw [hwl] at hk' ⊢
  have h1 : k < ((WordNode.dualWord w ++ w).map 𝐥𝐨).length := by rw [hcw, hwl]; omega
  have h2 : 2 * w.length - 1 - k < ((WordNode.dualWord w ++ w).map 𝐥𝐨).length := by rw [hcw, hwl]; omega
  refine plus_valsAt_eq_of_pres X r₀ t hid z (hk k h1) (hk _ h2) ?_ (hp k hk')
  have e := plusCapWord_readerCount_mirror X w k hk'
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at e
  simpa using e

/-- **The legs of the cap of the pairing of a rotation agree where the labels prescribed at its mirrored coordinates
agree** (Lemma 14.52, the hypothesis of `c ≠ 0` at the pairing of a rotation): as `plusClose_legsAgree_of_pres`, at the
coordinates `rotTermCoords` of the readers of the expanded pairing of the rotation of `Yr`. -/
theorem plusRotate_legsAgree_of_pres {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : Equiv.Perm 𝐕 → Matrix (𝐓𝐃).Reg (𝐓𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐓𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐓𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : Equiv.Perm 𝐕) (c : Fin M.blocks)
    {p : List (Fin (𝐔).letters)} (Lm Rm : List (Fin (𝐔).letters)) (Yr : Word)
    (eD : Expr (𝐔).signature p (Lm ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rm))) (o : ℕ)
    (tw : TSel (𝐫𝐝)) (fr : List ℕ)
    (h : TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE hid z)) tw
      (pairFront Lm.length fr (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o)))
    (hfr : Lm.length ≤ fr.length)
    (hk : ∀ m (hm : m < (rotWord (𝐔) 𝐥𝐨 Yr).length),
      (Expr.kindIdx t.E).getD ((rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o).getD m 0) 0 =
        ((rotWord (𝐔) 𝐥𝐨 Yr)[m]).succ)
    (hp : ∀ k < Yr.length,
      plusRootPres (runWs X Cp r₀) t.hE hid z ((rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o).getD k 0) =
        plusRootPres (runWs X Cp r₀) t.hE hid z
          ((rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o).getD (2 * Yr.length - 1 - k) 0)) :
    LegsAgree K ρ (Yr.map 𝐥𝐨).reverse ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
      ((tw.drop Lm.length).take (rotWord (𝐔) 𝐥𝐨 Yr).length) l) c := by
  have hdl : (WordNode.dualWord Yr).length = Yr.length := by simp [WordNode.dualWord]
  have hrw : rotWord (𝐔) 𝐥𝐨 Yr = (WordNode.dualWord Yr ++ Yr).map 𝐥𝐨 := rotWord_eq (𝐔) 𝐥𝐨 Yr
  have hcl : (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o).length = (rotWord (𝐔) 𝐥𝐨 Yr).length := by
    rw [hrw]
    unfold rotTermCoords
    rw [List.length_map, length_rotCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Yr]
    simp [hdl]
    omega
  have hcw : (rotWord (𝐔) 𝐥𝐨 Yr).length = 2 * (Yr.map 𝐥𝐨).reverse.length := by
    rw [hrw]; simp [hdl]; omega
  rw [← hcl]
  refine legsAgree_pairFront_mirror K (𝐡𝐫) ρ l _ c _ tw Lm.length fr _ h hfr (by rw [hcl, hcw]) fun k hk' => ?_
  have hwl : (Yr.map 𝐥𝐨).reverse.length = Yr.length := by simp
  rw [hwl] at hk' ⊢
  have h1 : k < (rotWord (𝐔) 𝐥𝐨 Yr).length := by rw [hcw, hwl]; omega
  have h2 : 2 * Yr.length - 1 - k < (rotWord (𝐔) 𝐥𝐨 Yr).length := by rw [hcw, hwl]; omega
  refine plus_valsAt_eq_of_pres X r₀ t hid z (hk k h1) (hk _ h2) ?_ (hp k hk')
  have e := plusCapWord_readerCount_mirror X Yr k hk'
  rw [← hrw, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at e
  simpa using e

end SymPlGH.Paper.Section14Record
